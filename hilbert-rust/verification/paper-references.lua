local function read(path)
  local file = assert(io.open(path, "rb"))
  local text = assert(file:read("*a"))
  file:close()
  return text
end
local bib = {}
for key, entry in read(arg[1]):gmatch("@%a+{([%w-]+),%s*(.-)\n}") do
  local url = entry:match("url%s*=%s*{([^}]+)}")
  local doi = entry:match("doi%s*=%s*{([^}]+)}")
  local preprint = entry:match("eprint%s*=%s*{([^}]+)}")
  bib[key] = assert(url or doi and ("https://doi.org/" .. doi)
                        or preprint and ("https://arxiv.org/abs/" .. preprint), key)
end

for index = 2, #arg do
  local tex = arg[index]
  local pdf = tex:gsub("%.tex$", ".pdf")
  local doc = assert(pdfe.open(pdf))
  local catalog = pdfe.getcatalog(doc)
  local destinations, cited, external = {}, {}, {}
  local function visit(node)
    local kids, names = node.Kids, node.Names
    if kids then for i = 1, #kids do visit(kids[i]) end end
    if names then
      for i = 1, #names, 2 do
        if names[i]:match("^cite%.") then destinations[names[i]] = names[i+1].D end
      end
    end
  end
  visit(catalog.Names.Dests)
  local pages = pdfe.pagestotable(doc)
  local last = #pages
  for page = 1, last do
    local annotations = pdfe.getpage(doc,page).Annots
    for i = 1, annotations and #annotations or 0 do
      local action = annotations[i].A
      if action and action.S == "GoTo" and action.D:match("^cite%.") then
        local target = assert(destinations[action.D], action.D)
        local _, _, object = pdfe.getfromarray(target, 1)
        assert(object == pages[last][3] and page < last, action.D)
        cited[action.D:match("@(.+)$")] = true
      elseif action and action.URI and page == last then
        local url = action.URI:gsub("\\([()\\])", "%1")
        external[url] = true
      end
    end
  end
  local expected = {}
  for group in read(tex):gmatch("%[(@[^%]]+)%]") do
    for key in group:gmatch("@([%w-]+)") do expected[key] = true end
  end
  local count = 0
  for key in pairs(expected) do
    assert(cited[key], key .. " has no citation link")
    assert(external[bib[key]], key .. " has no source link on the References page: " .. bib[key])
    count = count + 1
  end
  for key in pairs(cited) do assert(expected[key], key) end
  print(pdf, count .. " cited works link to named PDF destinations and to their sources on page " .. last)
end
