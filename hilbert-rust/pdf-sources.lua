-- Recover the source attachments using the PDF reader built into TeX Live.
local pdf, dir = arg[1], arg[2]
assert(pdf and dir, "usage: texlua pdf-sources.lua PAPER.pdf OUTPUT_DIRECTORY [rust|wat]")
local doc = assert(pdfe.open(pdf))
local files = pdfe.getcatalog(doc).Names.EmbeddedFiles.Names
local wanted = {["hilbert.rs"] = true, ["hilbert.table"] = true, ["verify.rs"] = true}
if arg[3] == "wat" then wanted = {["hilbert.wat"] = true, ["verify.mjs"] = true} end
for i = 1, #files, 2 do
    local name, entry = files[i], files[i + 1]
    assert(wanted[name] and entry.F == name, "unexpected PDF attachment")
    local data = assert(pdfe.readwholestream(entry.EF.F, true))
    local out = assert(io.open(dir .. "/" .. name, "wb"))
    assert(out:write(data))
    assert(out:close())
    wanted[name] = nil
end
assert(next(wanted) == nil, "missing PDF attachment")
