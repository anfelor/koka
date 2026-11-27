import std/os/env

type tree
  Leaf(value : int)
  Node(left : tree, right : tree)

type root
  Root(left : tree, right : tree)

// Reboxing q must use q's block or an empty token. Taking p's credit in
// q's shared branch would free it in the unique branch and lose its reuse.
noinline fip(1) fun rebuild(p : root, q : root) : tree
  match p
    Root(a,b) ->
      val t = match q
        Root(c,d) -> Node(c,d)
      Node(t,Node(a,b))

fun nodes(t : tree) : int
  match t
    Leaf(_) -> 0
    Node(l,r) -> 1 + nodes(l) + nodes(r)

fun main()
  // Runtime data prevents Closed from turning the inputs into globals.
  val n = get-args().length
  val p = Root(Node(Leaf(n),Leaf(n)),Leaf(n))
  val q = Root(Leaf(n),Node(Leaf(n),Leaf(n)))
  // Exercise shared inputs first, then unique inputs.
  println(nodes(rebuild(p,q)))
  println(nodes(rebuild(p,q)))
