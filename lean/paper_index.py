#!/usr/bin/env python3
"""Regenerate the paper index and the matching result checks (Python 3.11+)."""

import argparse
import re
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent
PAPER = "definable_gradient_nonoscillation_preprint.tex"
NS = "DefinableGradient"


@dataclass(frozen=True)
class Item:
    kind: str
    line: int
    labels: tuple[str, ...]


@dataclass
class Section:
    title: str
    line: int
    items: list[Item]


# The manuscript uses a single counter within each section. Section 1 uses
# ordinary amsthm environments; athm takes the kind and label as arguments.
START = re.compile(r"\\section\b(?!\*)|\\begin\s*\{(\w+)\}")
SECTION = re.compile(r"\s*(?:\[[^\]]*\]\s*)?\{([^{}]+)\}")
LABEL = re.compile(r"\s*\\label\s*(?:\[[^\]]*\]\s*)?\{([^{}]+)\}")
ARGS = re.compile(r"\s*\{(\w+)\}\s*\{([^{}]+)\}")
TITLE = re.compile(r"\s*\[[^\]]*\]")


def paper_sections(tex):
    tex = re.sub(r"(?<!\\)%[^\n]*", "", tex)
    tex = tex.partition(r"\end{document}")[0]
    kinds = set(re.findall(r"\\newtheorem\s*\{(\w+)\}\s*\[theorem\]", tex))
    kinds.add("theorem")
    sections = []
    seen = {}

    def record(label, line):
        if label in seen:
            raise ValueError(f"{PAPER}:{line}: duplicate label {label} (also line {seen[label]})")
        seen[label] = line

    # Include literal equation and section labels too: they share the label space.
    for label in LABEL.finditer(tex):
        if "#" not in label[1]:
            record(label[1], tex.count("\n", 0, label.start(1)) + 1)

    for match in START.finditer(tex):
        env = match[1]
        if env and env != "athm" and env not in kinds:
            continue
        line = tex.count("\n", 0, match.start()) + 1
        pos = match.end()
        if not env:
            title = SECTION.match(tex, pos)
            if not title:
                raise ValueError(f"{PAPER}:{line}: unsupported section heading")
            sections.append(Section(title[1], line, []))
            continue
        labels = []
        if env == "athm":
            args = ARGS.match(tex, pos)
            if not args or args[1] not in kinds:
                raise ValueError(f"{PAPER}:{line}: unsupported athm header")
            env, label = args.groups()
            record(label, line)
            labels.append(label)
            pos = args.end()
        if heading := TITLE.match(tex, pos):
            pos = heading.end()
        while label := LABEL.match(tex, pos):
            labels.append(label[1])
            pos = label.end()
        if not sections or not labels:
            raise ValueError(f"{PAPER}:{line}: {env} needs a section and a label")
        sections[-1].items.append(Item(env, line, tuple(labels)))
    if not any(section.items for section in sections):
        raise ValueError(f"{PAPER}: no numbered items found")
    return sections


# Only the source conventions used here, not a Lean parser. Keep line numbers
# through nested comments and strings, and distinguish namespaces from sections.
LEX = re.compile(r'/-|-/|--|"(?:\\.|[^"\\])*"')
COMMAND = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:public|noncomputable|protected|unsafe|partial)\s+)*"
    r"(namespace|section|end|def|abbrev|structure|class|theorem|lemma|opaque|inductive)"
    r"\b(?:\s+([\w'.]+))?"
)


def lean_commands(source):
    depth = 0
    for line, text in enumerate(source.splitlines(), 1):
        pos = 0
        parts = []
        while token := LEX.search(text, pos):
            if not depth:
                parts.append(text[pos:token.start()])
                if token[0] == "--":
                    pos = len(text)
                    break
                if token[0].startswith('"'):
                    parts.append('""')
            if token[0] == "/-":
                depth += 1
            elif token[0] == "-/" and depth:
                depth -= 1
                parts.append(" ")
            pos = token.end()
        if not depth:
            parts.append(text[pos:])
        if command := COMMAND.match("".join(parts)):
            yield line, *command.groups()


def declarations(root, wanted):
    found = {}
    for path in sorted((root / NS).rglob("*.lean")):
        scope = []
        rel = path.relative_to(root).as_posix()
        for line, kind, name in lean_commands(path.read_text(encoding="utf-8")):
            if kind == "namespace":
                scope.append(name)
            elif kind == "section":
                scope.append(None)
            elif kind == "end":
                if scope:
                    scope.pop()
            elif name:
                full = ".".join(s for s in [*scope, name] if s)
                if full not in wanted:
                    continue
                if full in found:
                    raise ValueError(f"{rel}:{line}: ambiguous declaration {full}")
                found[full] = (kind, f"{quote(rel)}#L{line}")
    return found


def result_audit(results):
    """Return the checks and the source line of each readable audit block."""
    lines = [f"import {NS}", "set_option pp.deepTerms true",
             "set_option pp.maxSteps 10000000", "set_option pp.proofs true", ""]
    checks, statements, anchors = [], [], {}
    for number, label, names in results:
        proof = f"{NS}.{names[0]}"
        checks.append(f"#check @{proof}")
        anchors[label] = len(lines) + 1
        lines.extend([f"-- {number} ({label})", checks[-1], f"#print axioms {proof}"])
        if len(names) == 2:
            statement = f"{NS}.{names[1]}"
            statements.append(f"#print {statement}")
            lines.extend([f"example : {statement} := {proof}", statements[-1]])
        lines.append("")
    return "\n".join([*lines, "set_option pp.all true", *checks, *statements, ""]), anchors


def validate(sections, mapping):
    if set(mapping) != {"results", "definitions"}:
        raise ValueError("PaperIndex.toml needs [results] and [definitions]")
    unused = set(mapping["results"]) | set(mapping["definitions"])
    if duplicate := set(mapping["results"]) & set(mapping["definitions"]):
        raise ValueError(f"mapped as both result and definition: {sorted(duplicate)}")
    wanted = set()
    for section in sections:
        for item in section.items:
            result = item.kind not in {"definition", "setting"}
            table = mapping["results" if result else "definitions"]
            for label in item.labels:
                names = table.get(label)
                if not names:
                    raise ValueError(f"{PAPER}:{item.line}: missing {item.kind} mapping for {label}")
                if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
                    raise ValueError(f"{label}: expected a list of Lean names")
                if result and (len(names) > 2 or len(item.labels) != 1):
                    raise ValueError(f"{label}: expected one result label, proof and optional statement")
                wanted.update(f"{NS}.{name}" for name in names)
                unused.remove(label)
    if unused:
        raise ValueError(f"labels missing from the paper: {', '.join(sorted(unused))}")
    return wanted


def generate(root):
    sections = paper_sections((root.parent / PAPER).read_text(encoding="utf-8"))
    mapping = tomllib.loads((root / "PaperIndex.toml").read_text(encoding="utf-8"))
    found = declarations(root, validate(sections, mapping))

    def lean(name, label, proof=False):
        full = f"{NS}.{name}"
        if full not in found:
            raise ValueError(f"{label}: cannot locate declaration {full}")
        kind, url = found[full]
        if proof and kind not in {"theorem", "lemma"}:
            raise ValueError(f"{label}: {full} is not a theorem or lemma")
        return f"[`{name}`]({url})"

    def paper(title, line):
        return f"[{title}](../{PAPER}#L{line})"

    results = (
        (f"{n}.{i}", item.labels[0], mapping["results"][item.labels[0]])
        for n, section in enumerate(sections, 1)
        for i, item in enumerate(section.items, 1)
        if item.labels[0] in mapping["results"]
    )
    audit, anchors = result_audit(results)
    lines = [
        "<!-- Generated by paper_index.py from PaperIndex.toml and the sources. Do not edit. -->",
        "# Paper-to-Lean index", "",
        f"The first column links to the [TeX source](../{PAPER}) at each numbered item.",
        "If the source is too large to preview, search the downloaded TeX file",
        "for the label in the second column, or use the item number in the PDF.", "",
        f"The Lean links omit the common namespace `{NS}`. An *inline*",
        "statement is the type of the linked theorem. Definitions and settings",
        "link to their principal declarations, sometimes in several files.",
        "The audit column links to the type and axiom checks for each result.", "",
        "See the [label mapping](PaperIndex.toml), [results audit](review/ResultsAudit.lean)",
        "and [Lean guide](README.md) for maintenance and verification.", "",
        " · ".join(f"[§{n}](#section-{n})" for n in range(1, len(sections) + 1)),
    ]
    for n, section in enumerate(sections, 1):
        lines.extend(["", f"## Section {n}", "", paper(section.title, section.line), "",
                      "Paper | TeX label | Lean statement or definition | Lean proof | Audit",
                      "--- | --- | --- | --- | ---"])
        for i, item in enumerate(section.items, 1):
            number = f"{n}.{i}"
            title = paper(f"{item.kind.title()} {number}", item.line)
            labels = ", ".join(f"`{label}`" for label in item.labels)
            label = item.labels[0]
            if label in mapping["results"]:
                names = mapping["results"][label]
                check = f"[Check](review/ResultsAudit.lean#L{anchors[label]})"
                proof = lean(names[0], label, proof=True)
                definition = lean(names[1], label) if len(names) == 2 else "*inline*"
            else:
                proof = check = "—"
                definition = "; ".join(
                    lean(name, key) for key in item.labels for name in mapping["definitions"][key]
                )
            lines.append(" | ".join([title, labels, definition, proof, check]))
    return {"PaperIndex.md": "\n".join(lines) + "\n",
            "review/ResultsAudit.lean": audit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on stale files without writing")
    args = parser.parse_args()
    outputs = generate(ROOT)
    stale = []
    for filename, expected in outputs.items():
        path = ROOT / filename
        if path.exists() and path.read_text(encoding="utf-8") == expected:
            continue
        if args.check:
            stale.append(filename)
        else:
            path.write_text(expected, encoding="utf-8")
            print(f"Updated {filename}")
    if stale:
        sys.exit(f"Stale: {', '.join(stale)}. Run python3 lean/paper_index.py from the repo root.")
    if args.check:
        print("Paper index and results audit are up to date.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"paper_index: {error}")
