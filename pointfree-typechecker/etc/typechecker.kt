package ptsrk.pointfree.typechecker

import collections.immutable.Default.*
import ptsrk.pointfree.typechecker.Part.*
import ptsrk.pointfree.typechecker.Term.*
import kotlin.test.*
import okio.ByteString.Companion.encodeUtf8

data Binder { Lambda `lam`, Pi `Π` }

data NormalTerm {
  Sort(rank : Nat) `𝒰 rank`
  Bind(kind : Binder, domain : NormalTerm, body : NormalTerm)
  Head(index : Nat, arguments : List<NormalTerm> = listOf())
}

data Term {
  Neutral(level : Nat, arguments : List<Term> = listOf())
  Spine(rule : Rule, ranks : List<Nat>, args : List<Term> = listOf(), at : Nat = Nat.ZERO) {
    val kind   get() = if (at < rule.lambdas) Binder.Lambda else Binder.Pi
    val domain get() = part(rule.domains[at])
    fun advance(x : Term) = Spine(rule, ranks, args + x, at + 1).reduce()
    fun reduce() : Term   = if (at == rule.domains.size) part(rule.tail) else this
    fun pi(vararg domains : Part, tail : Part) =
      Spine(Rule(listOf(*domains), Nat.ZERO, tail), ranks, args)
  }
  Sort(rank : Nat)
}

operator fun Term.invoke(x : Term) : Term = when (this) {
  is Neutral -> Neutral(level, arguments + x)
  is Spine -> {
    require(kind == Binder.Lambda) { "A product type cannot be applied" }
    advance(x)
  }
  is Sort -> error("A universe cannot be applied")
}

fun Term.eval(depth : Nat = Nat.ZERO) : NormalTerm = when (this) {
  is Neutral -> NormalTerm.Head(depth - (level + 1), arguments.map { it.eval(depth) })
  is Spine   -> NormalTerm.Bind(kind, domain.eval(depth),
                               advance(Neutral(depth)).eval(depth + 1))
  is Sort    -> NormalTerm.Sort(rank)
}

fun Term.inferTy(context : List<Term> = listOf()) : Term? = when (this) {
  is Neutral -> {
    val head = context.getOrNull(level) ?: error("Unbound variable")
    arguments.fold(head) { f, x ->
      require(f is Spine && f.kind == Binder.Pi &&
              x.checkTy(f.domain, context)) { "Ill-typed application" }
      f.advance(x)
    }
  }
  is Spine -> if (kind == Binder.Lambda) null else {
    val a = domain.inferTy(context) as? Sort ?: error("Expected a type in a universe")
    val b = advance(Neutral(context.size)).inferTy(context + domain) as? Sort
     ?: error("Expected a type in a universe")
    Sort(maxOf(a.rank + 1, b.rank))
  }
  is Sort -> Sort(Nat.ZERO)
}

fun Term.checkTy(expected : Term, context : List<Term> = listOf()) : Boolean {
  val depth = context.size
  if (this is Spine && kind == Binder.Lambda) {
    if (expected !is Spine || expected.kind != Binder.Pi) return false
    val x = Neutral(depth)
    return domain.eval(depth) == expected.domain.eval(depth) &&
     advance(x).checkTy(expected.advance(x), context + domain)
  }
  return inferTy(context)?.eval(depth) == expected.eval(depth)
}

data Judgement(term : Term, type : Term) {
  init {
    require(type.inferTy() is Sort) { "Type of an expression must be a type" }
    require(term.checkTy(type)) { "Subject does not have the declared type" }
  }
  infix fun hasType(candidate : Judgement) = (type.eval() == candidate.term.eval())
  operator fun invoke(argument : Judgement) : Judgement {
    require(type is Spine && type.kind == Binder.Pi) { "Expected a function" }
    require(type.domain.eval() == argument.type.eval()) { "Argument type mismatch" }
    return Judgement(term(argument.term), type.advance(argument.term))
  }
}

data Part {
  Ua, Ub, Uc, LastUniverse, A, B, Bx, Cxy, ITerm, KTerm, STerm, SType,
  Family, Motive, Branch, Section
}

data Rule(domains : List<Part>, lambdas : Nat, tail : Part)

fun Spine.part(p : Part) : Term = when (p) {
  Ua -> Sort(ranks[0])
  Ub -> Sort(ranks[1])
  Uc -> Sort(ranks[2])
  LastUniverse -> Sort(ranks.last())
  A     -> args[0]
  B     -> args[1]
  Bx    -> args[1](args.last())
  Cxy   -> args[2](args[3])(args[4])
  ITerm -> args.last()
  KTerm -> args[2]
  STerm, SType -> {
    val x = args.last()
    val head = if (p == STerm) args[3] else args[2]
    head(x)(args[4](x))
  }
  Family  -> pi(A, tail = Ub)
  Motive  -> pi(A, Bx, tail = Uc)
  Branch  -> pi(A, Bx, tail = Cxy)
  Section -> pi(A, tail = Bx)
}

fun Part.rank(r : List<Nat>) : Nat = when (this) {
  Ua, Ub, Uc, LastUniverse -> Nat.ZERO
  A     -> r[0]
  B, Bx -> r[1]
  SType -> r[2]
  Family  -> r[0] + 1
  Motive  -> maxOf(r[0], r[1]) + 1
  Branch  -> maxOf(r[0] + 1, r[1] + 1, r[2])
  Section -> maxOf(r[0] + 1, r[1])
  else    -> error("No universe rank needed for ${this}")
}

data Row(fields : Nat, rule : Rule) {
  fun instantiate(ranks : List<Nat>) : Judgement = with(rule) {
    require(ranks.size == fields) { "Wrong number of rank parameters" }
    val (typeTail, typeRanks) = when (tail) {
      ITerm, KTerm -> A to ranks
      STerm -> SType to ranks
      else  -> {
        val rank =
          domains.subList(lambdas, domains.size).foldRight(tail.rank(ranks)) { d, b ->
            maxOf(d.rank(ranks) + 1, b)
          }
        LastUniverse to (ranks + rank)
      }
    }
    val type = Rule(domains.subList(0, lambdas), Nat.ZERO, typeTail)
    Judgement(Spine(rule, ranks).reduce(), Spine(type, typeRanks).reduce())
  }
}

class Rows(val rows : MutableList<Row>, val domains : List<Part>) {
  fun row(fields : Nat, length : Nat, lambdas : Nat, tail : Part = LastUniverse) {
    rows += Row(fields, Rule(domains.subList(0, length), lambdas, tail))
  }
  fun exposures(fields : Nat, length : Nat, tail : Part = LastUniverse) {
    for (count : Nat in Nat.ZERO..length) row(fields, length, count, tail)
  }
}

val catalogue = listOf<Row>().mutate { rows ->
  fun group(vararg domains : Part, body : Rows.()-> Unit) =
    body(Rows(rows, listOf(*domains)))
  group(Ua, Family, A) {
    row(Nat(2), Nat(3), Nat(2), Bx)
    row(Nat(3), Nat(2), Nat.ZERO)
    row(Nat(3), Nat(2), Nat(1))
    row(Nat(2), Nat(1), Nat(1))
    row(Nat(2), Nat(1), Nat.ZERO)
    row(Nat(2), Nat(3), Nat(3), Bx)
    row(Nat(3), Nat(3), Nat.ZERO)
    row(Nat(3), Nat(2), Nat(2))
    for (count : Nat in Nat(1)..Nat(3)) row(Nat(3), Nat(3), count)
  }
  group(Ua, A) {
    row(Nat(1), Nat(2), Nat(2), ITerm)
    exposures(Nat(1), Nat(2), A)
    exposures(Nat(2), Nat(2))
  }
  group(Ua, Ub, A, B) {
    row(Nat(2), Nat(4), Nat(4), KTerm)
    exposures(Nat(2), Nat(4), A)
    exposures(Nat(3), Nat(4))
    exposures(Nat(3), Nat(2))
    exposures(Nat(3), Nat(3))
  }
  group(Ua, Family, Motive, Branch, Section, A) {
    row(Nat(3), Nat(6), Nat(6), STerm)
    exposures(Nat(3), Nat(6), SType)
    for (length : Nat in Nat(3)..Nat(6)) exposures(Nat(4), length)
  }
}

data Axioms(first : Nat, count : Nat, reference : String) {
  P(Nat.ZERO, Nat(11), "Product"), I(Nat(11), Nat(7), "Identity"),
  K(Nat(18), Nat(18), "Constant"), S(Nat(36), Nat(30), "Substitution");
  fun row(shape : Nat) = catalogue[first + shape - 1]
  operator fun invoke(shape : Nat, vararg ranks : java.math.BigInteger) =
    row(shape).instantiate(listOf(*ranks))
}

fun u(rank : Nat) = Judgement(Sort(rank), Sort(Nat.ZERO))

internal class TypecheckerTest {
  @kotlin.test.Test fun dependentProduct() {
    val product  = Axioms.P(Nat(1), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO)(u(Nat.ZERO))
    val identity = Axioms.I(Nat(1), java.math.BigInteger.ZERO)
    val result   = product(identity(u(Nat.ZERO)))
    assertEquals(NormalTerm.Bind(Binder.Pi, u(Nat.ZERO).term.eval(), NormalTerm.Head(Nat.ZERO)),
                 result.term.eval())
    assertTrue(result hasType u(Nat(1)))
    assertFailsWith<IllegalArgumentException> { product(identity(u(Nat(7)))) }
    val failure = assertFailsWith<IllegalArgumentException> { result.term(u(Nat.ZERO).term) }
    assertText(failure.message, "A product type cannot be applied")
  }
  @kotlin.test.Test fun dependentSubstitution() {
    val identity = Axioms.I(Nat(1), java.math.BigInteger.ZERO)
    val constant = Axioms.K(Nat(1), java.math.BigInteger.ONE, java.math.BigInteger.ZERO)
    val b = Axioms.P(Nat(4), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO)
    val c = constant(Axioms.P(Nat(5), java.math.BigInteger.ZERO, java.math.BigInteger.ONE))(u(Nat.ZERO))(Axioms.I(Nat(3), java.math.BigInteger.ZERO))
    val f = constant(Axioms.I(Nat(2), java.math.BigInteger.ZERO))(u(Nat.ZERO))(identity)
    val g = Axioms.P(Nat(4), java.math.BigInteger.ZERO, java.math.BigInteger("7"))
    val result   = Axioms.S(Nat(1), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO, java.math.BigInteger.ONE)(u(Nat.ZERO))(b)(c)(f)(g)(u(Nat(2)))
    val expected = identity(u(Nat(7)))
    assertEquals(expected.term.eval(), result.term.eval())
    assertEquals(expected.type.eval(), result.type.eval())
    assertTrue(result hasType Axioms.P(Nat(5), java.math.BigInteger("7"), java.math.BigInteger("7")))
    assertFailsWith<IllegalArgumentException> { result(u(Nat.ZERO)) }
  }
  @kotlin.test.Test fun betaConversionWithoutEta() {
    val id = Axioms.I(Nat(1), java.math.BigInteger.ZERO)(u(Nat.ZERO))
    val expanded = Axioms.P(Nat(6), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO)(u(Nat.ZERO))
    val short    = Axioms.I(Nat(1), java.math.BigInteger.ONE)(Axioms.P(Nat(5), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO))
    assertEquals(short.type.eval(), expanded.type.eval())
    assertNotEquals(short.term.eval(), expanded.term.eval())
    assertEquals(id.term.eval(), expanded(id).term.eval())
    assertFalse(id hasType id)
    val family = expanded(Axioms.P(Nat(4), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO))
    val domain = Axioms.P(Nat(1), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO)(u(Nat.ZERO))(family)
    assertEquals(id.term.eval(), Axioms.I(Nat(1), java.math.BigInteger.ONE)(domain)(id).term.eval())
  }
  @kotlin.test.Test fun constantKeepsItsOuterVariable() {
    val projected = Axioms.K(Nat(1), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO)(u(Nat.ZERO))(u(Nat.ZERO))
    val body = NormalTerm.Bind(Binder.Lambda, u(Nat.ZERO).term.eval(), NormalTerm.Head(Nat(1)))
    assertEquals(NormalTerm.Bind(Binder.Lambda, u(Nat.ZERO).term.eval(), body),
                 projected.term.eval())
    assertEquals(u(Nat(7)).term.eval(), projected(u(Nat(7)))(u(Nat(4))).term.eval())
  }
}

internal class JudgementTest {
  @kotlin.test.Test fun judgementFormation() {
    val u0 = Sort(Nat.ZERO)
    val identity = Axioms.I(Nat(1), java.math.BigInteger.ZERO)
    assertTrue(Judgement(identity.term, identity.type) hasType Axioms.I(Nat(2), java.math.BigInteger.ZERO))
    val missing = assertFailsWith<IllegalArgumentException> {
      Judgement(term = u0, type = identity.term)
    }
    assertText(missing.message, "Type of an expression must be a type")
    val unbound = assertFailsWith<IllegalStateException> {
      Judgement(u0, Neutral(Nat(java.math.BigInteger("18446744073709551616", 10))))
    }
    assertText(unbound.message, "Unbound variable")
    assertFailsWith<IllegalArgumentException> { Judgement(u0, Sort(Nat(1))) }
    val badBody = Spine(Rule(listOf(Ua), Nat.ZERO, A), listOf(Nat.ZERO), listOf(identity.term))
    assertFailsWith<IllegalStateException> { badBody.inferTy() }
    val domains  = listOf(A)
    val operands = listOf<Term>(u0)
    fun function(xs : List<Term>) = Spine(Rule(domains, Nat(1), ITerm), listOf(), xs)
    fun product(xs : List<Term>)  = Spine(Rule(domains, Nat.ZERO, A), listOf(), xs)
    val view = operands.subList(0, operands.size)
    val head = Neutral(Nat.ZERO, view)
    assertSame(view, head.arguments)
    assertEquals(listOf(u0, u0), assertIs<Neutral>(head(u0)).arguments)
    val good    = Judgement(function(view), product(view))
    val changed = operands.set(0, identity.term)
    assertTrue(function(changed).checkTy(product(changed)))
    assertFailsWith<IllegalStateException> {
      Judgement(function(changed), product(changed))
    }
    val expected = identity(u(Nat.ZERO))
    assertEquals(expected.term.eval(), good.term.eval())
    assertEquals(expected.type.eval(), good.type.eval())
  }
  fun variableIndex(some_level : Nat, some_depth : Nat) {
    if (some_level < some_depth) {
      val head = Neutral(some_level).eval(some_depth)
      assertEquals(NormalTerm.Head(some_depth - 1 - some_level), head)
    }
  }
  @kotlin.test.Test fun naturalRanksAndArity() {
    val high : Nat = Nat(java.math.BigInteger("18446744073709551616", 10))
    val next : Nat = Nat(java.math.BigInteger("18446744073709551617", 10))
    assertFailsWith<IllegalArgumentException> { Nat(-1) }
    assertEquals(next, high + 1)
    variableIndex(Nat.ZERO, next)
    variableIndex(high, next)
    variableIndex(next, high)
    assertEquals(NormalTerm.Sort(high), u(high).term.eval())
    val product = Axioms.I(Nat(2), next)
    assertTrue(product hasType u(next + 1))
    assertFailsWith<IllegalArgumentException> { Axioms.I(Nat(2), -java.math.BigInteger.ONE) }
    assertFailsWith<IllegalArgumentException> { Axioms.P(Nat(1), java.math.BigInteger.ZERO) }
    assertFailsWith<IllegalArgumentException> { Axioms.I(Nat(1), java.math.BigInteger.ZERO, java.math.BigInteger.ZERO) }
  }
  @kotlin.test.Test fun allRankZeroApplications() {
    val zero : Nat = Nat.ZERO
    val leaves     = listOf(u(Nat.ZERO)) + catalogue.map { row ->
      row.instantiate((1..row.fields).map { zero })
    }
    assertEquals(67, leaves.size)
    for (f in leaves) for (x in leaves) {
      val type    = f.type
      val product = type.eval() as? NormalTerm.Bind
      if (product?.kind == Binder.Pi && product.domain == x.type.eval()) {
        val result = f(x)
        assertEquals(f.term(x.term).eval(), result.term.eval())
        assertEquals(assertIs<Spine>(type).advance(x.term).eval(), result.type.eval())
      }
      else {
        assertFailsWith<IllegalArgumentException> { f(x) }
      }
    }
  }
}

internal class CatalogueTest {
  @kotlin.test.Test fun catalogueAgreesWithRocq() {
    val digest = catalogueGoals().encodeUtf8().sha256().hex()
    assertText(digest, "8a55d987cfb3d897cb59ad093d7a99d886c2a31e0212ddc10f8888b81c806dfb")
  }
  override fun NormalTerm.Bind.toString() = "(${kind} ${domain} ${body})"
  override fun NormalTerm.Head.toString() : String {
    val slot = (0 until index).fold("fzero") { i, _ -> "(fsucc ${i})" }
    val head = "(var ${slot})"
    return arguments.fold(head) { f, x -> "(app ${f} ${x})" }
  }
  fun catalogueGoals() : String {
    val samples = listOf<List<Nat>>(
     listOf(Nat.ZERO, Nat.ZERO, Nat.ZERO, Nat.ZERO), listOf(Nat(3), Nat(3), Nat(3), Nat(3)), listOf(Nat(4), Nat(1), Nat(2), Nat.ZERO),
     listOf(Nat.ZERO, Nat(4), Nat(1), Nat(2)), listOf(Nat(1), Nat.ZERO, Nat(4), Nat(2)), listOf(Nat(2), Nat(1), Nat.ZERO, Nat(4)))
    return buildString {
      appendLine("From PTSrk Require Import Syntax.")
      appendLine("From PTSrk.Combinatory Require Import ProductCatalogue IdentityCatalogue ConstantCatalogue SubstitutionCatalogue.")
      appendLine("Local Notation \"'𝒰' r\" := (Syntax.𝓤 r) (at level 1).")
      for (family in Axioms.entries) {
        for (shape : Nat in Nat(1)..family.count) {
          for (ranks in samples) {
            val row   = family.row(shape)
            val args  = ranks.subList(0, row.fields)
            val axiom = row.instantiate(args)
            val module = "${family.reference}Catalogue"
            val head   = "${module}.${family}${shape}"
            val params = (if (family == Axioms.S) ranks else args).joinToString(" ")
            val scheme = buildString {
              if (family == Axioms.S) {
                append("${module}.make")
                append(" ")
              }
              append(head)
              append(" ")
              append(params)
            }
            appendLine("Goal @${module}.subject 0 (${scheme}) = ${axiom.term.eval()} /\\")
            appendLine("     @${module}.declared_type 0 (${scheme}) = ${axiom.type.eval()}.")
            appendLine("Proof. split; reflexivity. Qed.")
          }
        }
      }
    }
  }
}
