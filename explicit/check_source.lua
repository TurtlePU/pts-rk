-- Run in the manuscript directory with texlua check_source.lua.
kpse.set_program_name("lualatex")
for _,name in ipairs({"markdown","markdown-parser","markdown-unicode-data"}) do
  package.preload[name]=function()
    return assert(loadfile("markdown/"..name..".lua"))()
  end
end
local file = assert(io.open(arg[1] or "Explicit_PTSrk.tex"))
local source = file:read("*a")
file:close()
local body = source:sub((source:find(":::Abstract")))
local convert = require("markdown").new{
  eagerCache=false, smartHybrid=true, fencedEnvs=true, headerAttributes=true,
  rawAttribute=true, inlineCodeAttributes=true, fencedCode=true, inlineNotes=true,
  citations=true, relativeReferences=true, underscores=false,
  texMathDollars=true, texMathSingleBackslash=true
}
local tex = convert(body)
local function count(text,pattern)
  local _,n = text:gsub(pattern,"")
  return n
end
local labels = {}
for id in tex:gmatch("\\label{(.-)}") do labels[id]=true end
for id in tex:gmatch("\\markdownRendererAttributeIdentifier{(.-)}") do labels[id]=true end
local refs=0
for id in body:gmatch("<#([%w%-]+)>") do
  assert(labels[id],"Unresolved label: "..id)
  refs=refs+1
end
assert(count(tex,"\\markdownRendererLink{")==refs)
assert(count(tex,"\\markdownRendererDisplayMath{")==count(body,"%$%$")/2)
local thms=count(tex,"\\begin{theorem}")
assert(thms==count(body,":::Theorem"))
assert(count(tex,"\\begin{proof}")==count(body,":::Proof"))
assert(not tex:match(":::"))
local bib=assert(io.open("bibliography.bib")):read("*a")
local citations=0
for command,keys in body:gmatch("%%(cite[pt]){([^}]+)}") do
  assert(tex:find("\\"..command.."{"..keys.."}",1,true),"Unparsed citation: "..keys)
  for id in keys:gmatch("[%w-]+") do
    assert(bib:find("{"..id..",",1,true),"Missing bibliography item: "..id)
    citations=citations+1
  end
end
assert(citations>0 and tex:find("\\bibliographystyle{plainnat}",1,true))
assert(tex:find("\\bibliography{bibliography}",1,true))
print(("Checked %d natbib references."):format(citations))
print(("Parsed %d theorems, %d displays and %d cross-references."):format(
  thms,count(tex,"\\markdownRendererDisplayMath{"),refs))
