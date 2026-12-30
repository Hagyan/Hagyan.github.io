#!/usr/bin/env python3
"""Build the static catalogue from the two approved-public recipe directories.
Metadata is JSON, each file's body is Markdown (shown as plain text).
No other paths or remote assets are read.
"""
import json
from pathlib import Path
root=Path(__file__).resolve().parents[1]/"trattoria"
items=[]
for book in ("food","bar"):
    for path in sorted((root/"content"/book/"recipes").glob("*.md")):
        raw=path.read_text(encoding="utf-8")
        if not raw.startswith("---\n"): raise ValueError(f"Missing front matter: {path}")
        meta, body=raw[4:].split("\n---\n",1)
        item=json.loads(meta)
        allowed={"title","english","category","subcategory","service","prep","description","image","occasion","serving","nutrition","ingredients","public"}
        if set(item)-allowed: raise ValueError(f"Unrecognized metadata fields: {path}")
        if item.get("public") is not True: continue
        if any(not isinstance(item.get(k),str) or not item[k].strip() for k in ("title","english","category","description")): raise ValueError(path)
        if item.get("image") and not (item["image"].startswith("assets/") and (root/item["image"]).resolve().is_relative_to(root/"assets") and (root/item["image"]).is_file()): raise ValueError(f"Invalid image: {path}")
        item.pop("public")
        items.append(dict(item,book=book,id=f"{book}-{path.stem}",instructions=body.strip()))
if len({item["id"] for item in items})!=len(items): raise ValueError("Duplicate ids")
output=json.dumps(items,ensure_ascii=False,indent=2)
(root/"catalog.json").write_text(output+"\n",encoding="utf-8")
print(f"Built {len(items)} approved public entries")
