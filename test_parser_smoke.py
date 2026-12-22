import ast, re
from typing import Callable, Dict, Tuple, Optional, List
from pathlib import Path
src=(Path(__file__).resolve().parents[1] / 'bot.py').read_text(encoding='utf-8')
tree=ast.parse(src)
# Load pure parser functions without importing external Telegram/SQLAlchemy packages.
ns={'re':re,'Callable':Callable,'Dict':Dict,'Tuple':Tuple,'Optional':Optional,'List':List,'TIME_UNITS':{'دقیقه':'m','ساعت':'h','روز':'d'},'DIGITS':str.maketrans('۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩','01234567890123456789')}
for node in tree.body:
    if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef)) and node.name in {'normalize_fa','build_args','persian_duration'}:
        exec(compile(ast.Module(body=[node],type_ignores=[]),'<parser>','exec'),ns)
# Build a fake command table to validate parsing behaviors.
checks = [
 ('none empty', ns['build_args']('none','',False), []),
 ('text multiline', ns['build_args']('text','سلام\nخوش آمدید',False), ['سلام','خوش','آمدید']),
 ('reply target', ns['build_args']('target_time',ns['normalize_fa']('۳۰ دقیقه'),True), ['30m']),
 ('compact Persian duration', ns['build_args']('target_time',ns['normalize_fa']('۳۰دقیقه'),True), ['30m']),
 ('compact English duration', ns['build_args']('target_time','2h',True), ['2h']),
 ('target username', ns['build_args']('target_time','@someone 1 روز',False), ['@someone','1d']),
 ('optional own target', ns['build_args']('optional_target','',False), []),
 ('optional username', ns['build_args']('optional_target','@someone',False), ['@someone']),
 ('bad optional args', ns['build_args']('optional_target','@someone extra',False), None),
 ('Persian digit normalization', ns['normalize_fa']('ي ك ۱۲۳٤٥'), 'ی ک 12345'),
]
for label, got, want in checks:
    assert got == want, (label, got, want)
# Every function referenced in the Persian command table must exist.
func_defs={n.name for n in ast.walk(tree) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
# Extract names in tuple first positions from the table's source and compare via AST.
for node in ast.walk(tree):
    if isinstance(node,ast.FunctionDef) and node.name=='persian_commands':
        names=[]
        for n in ast.walk(node):
            if isinstance(n,ast.Tuple) and len(n.elts)==4 and isinstance(n.elts[1],ast.Name):
                
                if n.elts[1].id != 'func': names.append(n.elts[1].id)
        missing=set(names)-func_defs
        assert not missing, f'missing handlers: {missing}'
print(f'PASS: {len(checks)} parser checks; all Persian command handlers resolve; syntax OK')
