"""Which rules does a change affect? Used by `mutate.py --changed`.

A rule is affected if its own text changed, if something it uses changed (a definition or a structure, directly or through others), or if a test
that looks at it was changed or deleted. Names are compared as words, in files that import each other. Two things with the
same name count as one: better a rule too many than one too few. Comments do not count. Everything rests on
`GovLean/Core`: a change to what is already there affects every rule.
"""
import collections, re

COMMENT_OR_STRING = re.compile(r'"(?:\\.|[^"\\])*"|/-.*?-/|--[^\n]*', re.S)
STRING = re.compile(r'"(?:\\.|[^"\\])*"')
WORD = re.compile(r"[\w'!?]+(?![\w'!?]|\s*:=)")  # not the field in `{ field := value }`: that is no use of a definition with the same name
DECLARATION = re.compile(r"^(?=(?!deriving|termination_by|decreasing_by)[a-z@#])", re.M)
NAME = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:(?:private|partial|unsafe)\s+)*(?:def|abbrev|structure|inductive|instance|theorem|elab)\s+(?:[\w'!?]+\.)*([\w'!?]+)")
IMPORT = re.compile(r"^import ([\w.]+)", re.M)
IS_TEST = re.compile(r"example|theorem|#guard")
CHANGES_NO_ANSWER = re.compile(r"import|open|end|namespace|section|variable|instance[^\n]*Decidable")

# One item of a declaration: a rule of a list, a field of a structure, or the first lines.
Part = collections.namedtuple("Part", "file declaration name test first ids words")


def parts(file, text, rule_ids):
    """{text of the part: Part}. The number of the declaration tells which parts belong together."""
    text = COMMENT_OR_STRING.sub(lambda m: m[0] if m[0][0] == '"' else "", text)
    text = text.replace("«", "").replace("»", "")
    found = {}
    for number, declaration in enumerate(DECLARATION.split(text)):
        if not declaration.strip() or CHANGES_NO_ANSWER.match(declaration):
            continue
        named = NAME.match(declaration)
        test = file.startswith("Tests/") or bool(IS_TEST.match(declaration))
        for i, part in enumerate(re.split(r"^  (?=\S)", declaration, flags=re.M)):
            ids = {s[1:-1] for s in STRING.findall(part)} & rule_ids
            key = (named and named[1], " ".join(part.split()).rstrip("], "))
            found[key] = Part(file, (file, number), named and named[1], test, i == 0, ids, set(WORD.findall(STRING.sub("", part))))
    return found


def visible_files(files):
    """{file: the files whose definitions it can use}, itself included."""
    imports = {f: {m.replace(".", "/") + ".lean" for m in IMPORT.findall(text)} & files.keys() for f, text in files.items()}
    visible = {}

    def visit(f):
        if f not in visible:
            visible[f] = {f}.union(*(visit(g) for g in imports[f]))
        return visible[f]

    for f in files:
        visit(f)
    return visible


def changed_rules(old, new, rule_ids):
    """The affected rules. `old` and `new` map each Lean file to its text."""
    before, after = ({f: parts(f, text, rule_ids) for f, text in files.items()} for files in (old, new))
    if any(k not in after.get(f, {}) for f in before if f.startswith("GovLean/Core/") for k in before[f]):
        return set(rule_ids)
    all_parts = [p for f in after for p in after[f].values()]
    sources, tests_before = [p for p in all_parts if not p.test], [p for f in before for p in before[f].values() if p.test]
    ids_in = collections.defaultdict(set)  # a declaration, or a file
    for p in sources:
        ids_in[p.declaration] |= p.ids
        ids_in[p.file] |= p.ids

    def follow(changed, among, visible):
        """The changed parts, the parts that use them, the parts that use those, and so on."""
        reached, names = list(changed), set()
        for p in reached:  # grows while we go through it
            if p.name and (p.file, p.name) not in names:
                names.add((p.file, p.name))
                reached += [q for q in among if p.name in q.words and p.file in visible[q.file] and q.declaration != p.declaration]
        return reached

    # A new test cannot hide an error, and a deleted rule has none. So: rules as they are now, tests as they were.
    changed = [p for f in after for k, p in after[f].items() if not p.test and k not in before.get(f, {})]
    lost_tests = [p for f in before for k, p in before[f].items() if p.test and k not in after.get(f, {})]
    visible_before = visible_files(old)
    lost_tests = follow(lost_tests, tests_before, visible_before)
    tested = {(f, w) for p in lost_tests for f in visible_before[p.file] for w in p.words}
    changed += [p for p in sources if p.first and (p.file, p.name) in tested and not p.file.startswith("GovLean/Core/")]

    affected = set().union(*(p.ids for p in lost_tests)) & rule_ids
    for p in follow(changed, sources, visible_files(new)):
        # Nothing tells who uses an instance or a macro, which have no name: then the whole file counts.
        affected |= ids_in[p.file] if p.name is None else ids_in[p.declaration] if p.first else p.ids
    return affected
