-- Verify each bibliography link and the external sources of published works.
local function read(path)
    local file = assert(io.open(path, "rb"))
    local text = file:read("*a")
    file:close()
    return text
end
local doc = assert(pdfe.open(arg[1]))
local urls, unpublished = {}, {}
for kind, key, entry in read(arg[3]):gmatch("@(%a+){([%w-]+),([^@]+)") do
    unpublished[key] = kind == "unpublished"
    local url = entry:match("url%s*=%s*{([^}]+)}")
    local doi = entry:match("doi%s*=%s*{([^}]+)}")
    local eprint = entry:match("eprint%s*=%s*{([^}]+)}")
    urls[key] = url or doi and ("https://doi.org/" .. doi) or eprint and ("https://arxiv.org/abs/" .. eprint)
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
        elseif action and action.S == "GoTo" then
            local key = action.D:match("^cite%..-@([%w-]+)$")
            if key then cited[key] = assert(targets[action.D], action.D) end
        end
    end
end
local text, checked = read(arg[2]), {}
local function check(key)
    local page = assert(cited[key], "Missing citation link for " .. key)
    if urls[key] then
        assert(links[page][urls[key]], "Missing source link for " .. key)
    else
        assert(unpublished[key], "Missing source for " .. key)
    end
    checked[key] = true
end
for group in text:gmatch("\\autocite[^{}]*{([^}]+)}") do
    for key in group:gmatch("[%w-]+") do check(key) end
end
for group in text:gmatch("%[(@[^%]]+)%]") do
    for key in group:gmatch("@([%w-]+)") do check(key) end
end
assert(next(checked), "No citations found")
