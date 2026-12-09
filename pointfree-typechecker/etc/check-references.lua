-- Follow each citation to its bibliography entry and its online or repository source.
local function read(path)
    local file = assert(io.open(path, "rb"))
    local text = file:read("*a")
    file:close()
    return text
end
local function pdf_key(path)
    return sha2.digest256(read(path))
end
local paper_dir = arg[2]:match("^(.*[/\\])") or ""
local bib_dir = arg[3]:match("^(.*[/\\])") or ""
local doc = assert(pdfe.open(arg[1]))
local sources = {}
for key, entry in read(arg[3]):gmatch("@%a+{([%w-]+),([^@]+)") do
    local url = entry:match("url%s*=%s*{([^}]+)}")
    local doi = entry:match("doi%s*=%s*{([^}]+)}")
    local eprint = entry:match("eprint%s*=%s*{([^}]+)}")
    local file = entry:match("file%s*=%s*{([^}]+)}")
    sources[key] = file and pdf_key(bib_dir .. "../../" .. file) or url
        or doi and ("https://doi.org/" .. doi)
        or eprint and ("https://arxiv.org/abs/" .. eprint)
end
local targets, cited, links = {}, {}, {}
local function destinations(node)
    if node.Kids then for i = 1, #node.Kids do destinations(node.Kids[i]) end end
    if node.Names then
        for i = 1, #node.Names, 2 do
            local _, _, page = pdfe.getfromarray(node.Names[i+1].D, 1)
            targets[node.Names[i]] = page
        end
    end
end
destinations(pdfe.getcatalog(doc).Names.Dests)
for number, page in ipairs(pdfe.pagestotable(doc)) do
    local outgoing = {}
    links[page[3]] = outgoing
    local annotations = pdfe.getpage(doc, number).Annots
    for i = 1, annotations and #annotations or 0 do
        local action = annotations[i].A
        if action and action.URI then
            outgoing[action.URI:gsub("\\([()\\])", "%1")] = true
        elseif action and action.S == "GoToR" then
            local file = action.F
            outgoing[pdf_key(paper_dir .. (type(file) == "string" and file or file.F))] = true
        elseif action and action.S == "GoTo" then
            local key = action.D:match("^cite%..-@([%w-]+)$")
            if key then cited[key] = assert(targets[action.D], action.D) end
        end
    end
end
local text, checked = read(arg[2]), {}
local function check(key)
    local page = assert(cited[key], "Missing citation link for " .. key)
    assert(links[page][sources[key]], "Missing source link for " .. key)
    checked[key] = true
end
for group in text:gmatch("\\autocite[^{}]*{([^}]+)}") do
    for key in group:gmatch("[%w-]+") do check(key) end
end
for group in text:gmatch("%[(@[^%]]+)%]") do
    for key in group:gmatch("@([%w-]+)") do check(key) end
end
assert(next(checked), "No citations found")
