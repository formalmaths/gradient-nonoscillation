% Numeric bibliography for the definable gradient paper.
% Alphabetical by author list, then year and title. Anonymous works use the title.
ENTRY
  { address archiveprefix author booktitle doi edition editor eid eprint
    howpublished institution journal month note number pages pagetotal
    publisher series title type url urldate volume year }
  {} {}

INTEGERS { i n count }
STRINGS { people }

FUNCTION {emphasize}
{ "\emph{" swap$ * "}" * }

FUNCTION {comma} { ", " write$ }

FUNCTION {names}
{ 'people :=
  people num.names$ 'n :=
  #0 'i :=
  { i n < }
  { i #1 + 'i :=
    i #1 >
      { i n = { " and " write$ } 'comma if$ }
      'skip$
    if$
    people i "{f.~}{vv }{ll}{ jj}" format.name$ write$
  }
  while$
}

FUNCTION {date}
{ month empty$ 'skip$ { month write$ " " write$ } if$
  year write$ }

FUNCTION {publication}
{ publisher empty$ 'skip$ { publisher write$ comma } if$
  address empty$ 'skip$ { address write$ comma } if$
  edition empty$ 'skip$ { edition write$ " edition" write$ comma } if$
  date }

FUNCTION {volume.year}
{ volume empty$ 'skip$ { " \textbf{" volume * "}" * write$ } if$
  number empty$ 'skip$ { "(" number * ")" * write$ } if$
  " (" year * ")" * write$ }

FUNCTION {article}
{ title write$ comma journal emphasize write$
  series empty$ 'skip$ { " (" series * ")" * write$ } if$
  volume.year
  pages empty$ 'skip$ { comma pages write$ } if$
  eid empty$ 'skip$ { ", Paper No. " eid * write$ } if$
  pagetotal empty$ 'skip$ { comma pagetotal " pages" * write$ } if$
}

FUNCTION {editors}
{ editor names editor num.names$ #1 = { " (ed.)" } { " (eds.)" } if$ write$ }

FUNCTION {book}
{ author empty$ { editor empty$ 'skip$ { editors comma } if$ } 'skip$ if$
  title emphasize write$ comma
  series empty$ 'skip$
    { series write$ volume empty$ 'skip$ { " " volume * write$ } if$ comma }
  if$
  publication }

FUNCTION {incollection}
{ title write$ ", in " write$ booktitle emphasize write$
  editor empty$ 'skip$
    { comma editors }
  if$
  series empty$ 'skip$ { comma series write$ } if$
  publisher empty$
    { volume.year }
    { volume empty$ 'skip$ { " \textbf{" volume * "}" * write$ } if$
      number empty$ 'skip$ { " " number * write$ } if$
      comma publication }
  if$
  pages empty$ 'skip$ { comma pages write$ } if$
}

FUNCTION {inproceedings} { incollection }

FUNCTION {techreport}
{ title write$ comma institution write$ " " type * " " * number * write$ comma date }

FUNCTION {misc}
{ eprint empty$
    { title emphasize write$
      author empty$
        { ". " note * write$ }
        'skip$
      if$
      howpublished empty$ 'skip$ { comma howpublished write$ } if$
      year empty$ 'skip$ { comma date } if$
      urldate empty$ 'skip$ { ", accessed " urldate * write$ } if$ }
    { title write$ ", preprint (" year * "), \href{" * url * "}{" *
      archiveprefix * ":" * eprint * "}" * write$ }
  if$ }

FUNCTION {default.type} { misc }

FUNCTION {entry}
{ newline$ "\bibitem{" cite$ * "}" * write$ newline$
  author empty$ 'skip$ { author names comma } if$
  call.type$
  "." write$
  author empty$ 'skip$
    { note empty$ 'skip$ { " " write$ note add.period$ write$ } if$ }
  if$
  doi empty$
    { eprint empty$
        { url empty$ 'skip$ { " \url{" url * "}." * write$ } if$ }
        'skip$
      if$ }
    { " \doi{" doi * "}." * write$ }
  if$
  newline$ }

FUNCTION {normalize}
{ purify$ "l" change.case$ }

% Wider separators put a single-author work before that author's joint works.
FUNCTION {sort.names}
{ 'people :=
  people num.names$ 'n :=
  #0 'i :=
  ""
  { i n < }
  { i #1 + 'i :=
    i #1 > { "   " * } 'skip$ if$
    people i "{vv }{ll}{  ff}{  jj}" format.name$ normalize *
  }
  while$ }

FUNCTION {prepare}
{ author empty$
    { editor empty$ { title normalize } { editor sort.names } if$ }
    { author sort.names }
  if$
  "    " * year empty$ { "" } { year } if$ * "    " * title normalize *
  "    " * cite$ *
  #1 entry.max$ substring$ 'sort.key$ :=
  count #1 + 'count := }

READ
ITERATE {prepare}
SORT

FUNCTION {begin.bib}
{ "\begin{thebibliography}{" count int.to.str$ * "}" * write$ newline$ }

FUNCTION {end.bib}
{ newline$ "\end{thebibliography}" write$ newline$ }

EXECUTE {begin.bib}
ITERATE {entry}
EXECUTE {end.bib}
