type doc
  Text(s : string)
  Cat(a : doc, b : doc)

fun render(a : (maybe<(string,string)>,t), f : t -> <div|e> doc) : <div|e> doc
  match a
    (Just((s,_)),x) -> Cat(Text(s), Cat(Text("as"), f(x)))
    (Nothing,x) -> f(x)

fun main()
  match render((Just(("a","b")), "c"), Text)
    Cat(Text(s),_) -> println(s)
    _ -> println("other")
