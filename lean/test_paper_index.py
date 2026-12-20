"""Exercise the generator on a tiny checkout, never editing the real sources."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from shutil import copyfile

import paper_index as index


TEX = r"""\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{definition}[theorem]{Definition}
\section{Intro}
% \begin{theorem}\label{ignored}
\begin{theorem}
\label{first}
\end{theorem}
\begin{definition}[Two notions]\label[definition]{a}\label{b}
\end{definition}
\section{Proof}
\begin{athm}{lemma}{last}
\end{athm}
"""
MAP = """[results]
"last" = ["X.proof"]
"first" = ["proof", "Statement"]
[definitions]
"a" = ["A"]
"b" = ["X.B"]
"""
LEAN = '''namespace DefinableGradient
def Statement : Prop := True
theorem proof : Statement := trivial
/- Nested /- comment -/
theorem proof : True := trivial
-/
def A := 1
namespace X
section Aux
def B := 2
end Aux
theorem proof : True := trivial
end X
end DefinableGradient
'''


class PaperIndexTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "lean"
        (self.root / index.NS).mkdir(parents=True)
        (self.root / "review").mkdir()
        self.tex = self.root.parent / index.PAPER
        self.source = self.root / index.NS / "Proof.lean"
        self.tex.write_text(TEX, encoding="utf-8")
        self.source.write_text(LEAN, encoding="utf-8")
        (self.root / "PaperIndex.toml").write_text(MAP, encoding="utf-8")

    def test_links_and_audit_follow_paper_order(self):
        outputs = index.generate(self.root)
        md = outputs["PaperIndex.md"]
        self.assertIn(f"[Theorem 1.1](../{index.PAPER}#L5)", md)
        self.assertIn("Definition 1.2", md)
        self.assertIn("`a`, `b`", md)
        self.assertIn("X.B`](DefinableGradient/Proof.lean#L10)", md)
        self.assertIn("X.proof`](DefinableGradient/Proof.lean#L12)", md)
        audit = outputs["review/ResultsAudit.lean"]
        self.assertLess(audit.index("-- 1.1 (first)"), audit.index("-- 2.1 (last)"))
        self.assertIn("example : DefinableGradient.Statement := DefinableGradient.proof", audit)

    def test_audit_links_follow_block_lengths(self):
        for mapping in (MAP, MAP.replace('["proof", "Statement"]', '["proof"]')):
            with self.subTest(mapping=mapping):
                (self.root / "PaperIndex.toml").write_text(mapping, encoding="utf-8")
                outputs = index.generate(self.root)
                audit = outputs["review/ResultsAudit.lean"].splitlines()
                rows = [line for line in outputs["PaperIndex.md"].splitlines()
                        if line.startswith(("[Theorem ", "[Definition ", "[Lemma "))]
                self.assertEqual(len(rows), 3)
                self.assertTrue(rows[1].endswith(" | — | —"))
                for row, header in [(rows[0], "-- 1.1 (first)"), (rows[2], "-- 2.1 (last)")]:
                    link = f"[Check](review/ResultsAudit.lean#L{audit.index(header) + 1})"
                    self.assertTrue(row.endswith(" | " + link))

    def test_invalid_paper(self):
        for extra, error in [
            (r"\begin{athm}{lemma}{first}", "duplicate label first"),
            (r"\label{last}", "duplicate label last"),
            (r"\begin{lemma}", "needs a section and a label"),
            (r"\begin{athm}{lemma}{new}", "missing lemma mapping for new"),
        ]:
            with self.subTest(extra=extra), self.assertRaisesRegex(ValueError, error):
                self.tex.write_text(TEX + extra, encoding="utf-8")
                index.generate(self.root)

    def test_deleted_label(self):
        self.tex.write_text(TEX.split(r"\begin{athm}")[0], encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "labels missing from the paper: last"):
            index.generate(self.root)

    def test_missing_and_ambiguous_names(self):
        for source, error in [(LEAN.replace("namespace X", "namespace Y"), "cannot locate"),
                              (LEAN + LEAN, "ambiguous declaration")]:
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                self.source.write_text(source, encoding="utf-8")
                index.generate(self.root)

    def test_check_is_read_only_and_regeneration_follows_moves(self):
        cli = self.root / "paper_index.py"
        copyfile(index.__file__, cli)

        def run(*args, expected=0):
            proc = subprocess.run([sys.executable, "-B", cli, *args], cwd=self.root.parent,
                                  capture_output=True, text=True)
            self.assertEqual(proc.returncode, expected, proc.stderr)
            return proc.stderr

        run()
        run("--check")
        md = self.root / "PaperIndex.md"
        before = md.read_bytes()
        self.tex.write_text("\n" + TEX, encoding="utf-8")
        self.source.rename(self.source.with_name("Moved.lean"))
        self.assertIn("Stale: PaperIndex.md", run("--check", expected=1))
        self.assertEqual(before, md.read_bytes())
        run()
        run("--check")
        self.assertIn("Moved.lean#L12", md.read_text(encoding="utf-8"))
        self.assertIn(".tex#L6)", md.read_text(encoding="utf-8"))
