package ptsrk.normsubst.typechecker

import collections.immutable.Default.*
import ptsrk.normsubst.typechecker.NormalTerm.*
import kotlin.test.*

data Binder { Lambda, Pi }

data Term {
  Sort(rank : Nat)
  Var(index : Nat)
  App(function : Term, argument : Term)
  Bind(kind : Binder, domain : Term, body : Term)
}

val zero : Nat = Nat.ZERO

fun u(rank : Nat) = Term.Sort(rank)

fun v(index : Nat) = Term.Var(index)

fun lam(domain : Term, body : Term) = Term.Bind(Binder.Lambda, domain, body)

fun pi(domain : Term, body : Term)  = Term.Bind(Binder.Pi, domain, body)

operator fun Term.invoke(x : Term) = Term.App(this, x)

data NormalTerm {
  Sort(rank : Nat) `𝒰 rank`
  Bind(kind : Binder, domain : NormalTerm, body : NormalTerm)
  Head(index : Nat, args : List<NormalTerm> = listOf())
}

fun NormalTerm.walk(cut : Nat, image : (Nat, Nat)-> NormalTerm) : NormalTerm =
  when (this) {
    is Sort -> this
    is Bind -> Bind(kind, domain.walk(cut, image), body.walk(cut + 1, image))
    is Head -> {
      val head = if (index < cut) Head(index) else image(index, cut)
      args.fold(head) { f, a -> f.applyTo(a.walk(cut, image)) }
    }
  }

fun NormalTerm.lift(by : Nat, cut : Nat = Nat.ZERO) : NormalTerm =
  if (by == zero) this else walk(cut) { i, _ -> Head(i + by) }

fun NormalTerm.subst(x : NormalTerm, at : Nat = Nat.ZERO) : NormalTerm =
  walk(at) { i, k -> if (i == k) x.lift(k) else Head(i - 1) }

fun NormalTerm.applyTo(x : NormalTerm) : NormalTerm = when (this) {
  is Head -> Head(index, args + x)
  is Bind -> {
    require(kind == Binder.Lambda) { "Expected a lambda" }
    body.subst(x)
  }
  is Sort -> error("A universe cannot be applied")
}

data Context(domain : NormalTerm, outer : Context?)

data Judgement(term : NormalTerm, type : NormalTerm)

fun lookup(ctx : Context?, index : Nat, distance : Nat = index + 1) : NormalTerm {
  require(ctx != null) { "Unbound variable" }
  return if (index == zero) ctx.domain.lift(distance)
         else lookup(ctx.outer, index - 1, distance)
}

fun Term.Bind.deriveBinder(ctx : Context?) : Judgement {
  val a = domain.derive(ctx)
  val s = a.type
  require(s is Sort) { "A binder domain must be a type" }
  val b = body.derive(Context(a.term, ctx))
  val value = Bind(kind, a.term, b.term)
  if (kind == Binder.Lambda) return Judgement(value, Bind(Binder.Pi, a.term, b.type))
  val t = b.type
  require(t is Sort) { "A product body must be a type" }
  return Judgement(value, Sort(maxOf(s.rank + 1, t.rank)))
}

fun Term.App.deriveApp(ctx : Context?) : Judgement {
  val f = function.derive(ctx)
  val p = f.type
  require(p is Bind && p.kind == Binder.Pi) { "Expected a function" }
  val x = argument.derive(ctx)
  require(p.domain == x.type) { "Argument type mismatch" }
  return Judgement(f.term.applyTo(x.term), p.body.subst(x.term))
}

fun Term.derive(ctx : Context? = null) : Judgement = when (this) {
  is Term.Sort -> Judgement(Sort(rank), Sort(Nat.ZERO))
  is Term.Var  -> Judgement(Head(index), lookup(ctx, index))
  is Term.Bind -> deriveBinder(ctx)
  is Term.App  -> deriveApp(ctx)
}

fun Term.eval() = derive().term

fun Term.checkTy(expected : Term) : Boolean {
  val j = derive()
  val a = expected.derive()
  return a.type is Sort && j.type == a.term
}

internal class TypecheckerTest {
  @kotlin.test.Test fun dependentIdentity() {
    val id = lam(u(Nat.ZERO), lam(v(Nat.ZERO), v(Nat.ZERO)))
    val j  = id(u(Nat.ZERO))(u(Nat(7))).derive()
    assertEquals(Judgement(Sort(Nat(7)), Sort(Nat.ZERO)), j)
    assertTrue(u(Nat(7)).checkTy(id(u(Nat.ZERO))(u(Nat.ZERO))))
    assertFalse(u(Nat(7)).checkTy(u(Nat(1))))
    assertFalse(u(Nat(7)).checkTy(id))
  }
  @kotlin.test.Test fun captureUnderBinders() {
    val k = lam(u(Nat.ZERO), lam(u(Nat.ZERO), v(Nat(1))))
    assertEquals(lam(u(Nat.ZERO), lam(u(Nat.ZERO), v(Nat(1)))).eval(), lam(u(Nat.ZERO), k(v(Nat.ZERO))).eval())
    val choose = lam(u(Nat.ZERO), lam(v(Nat.ZERO), lam(v(Nat(1)), v(Nat(1)))))
    val j = lam(u(Nat.ZERO), choose(v(Nat.ZERO))).derive()
    assertEquals(Bind(Binder.Lambda, Sort(Nat.ZERO),
                 Bind(Binder.Lambda, Head(Nat.ZERO), Bind(Binder.Lambda, Head(Nat(1)), Head(Nat(1))))),
                 j.term)
  }
  @kotlin.test.Test fun indicesAcrossABinder() {
    val body = Head(Nat(2), listOf(Head(Nat(1)), Head(Nat.ZERO)))
    val t = Bind(Binder.Pi, Head(Nat.ZERO), body)
    assertEquals(Bind(Binder.Pi, Head(Nat(2)), Head(Nat(4), listOf(Head(Nat(3)), Head(Nat.ZERO)))),
                 t.lift(Nat(2)))
    assertEquals(Bind(Binder.Pi, Head(Nat(1)), Head(Nat(1), listOf(Head(Nat(2)), Head(Nat.ZERO)))),
                 t.subst(Head(Nat(1))))
  }
  @kotlin.test.Test fun newlyExposedApplications() {
    val arrows = pi(u(Nat.ZERO), pi(u(Nat.ZERO), u(Nat.ZERO)))
    val body   = lam(arrows, v(Nat.ZERO)(u(Nat(2)))(u(Nat(7))))
    val first  = lam(u(Nat.ZERO), lam(u(Nat.ZERO), v(Nat(1))))
    assertEquals(Judgement(Sort(Nat(2)), Sort(Nat.ZERO)), body(first).derive())
  }
  @kotlin.test.Test fun asymmetricProductRanks() {
    val a = lam(u(Nat(255)), pi(v(Nat.ZERO), u(Nat.ZERO)))
    assertEquals(Bind(Binder.Pi, Sort(Nat(255)), Sort(Nat(256))), a.derive().type)
    val b = lam(u(Nat(7)), lam(u(Nat(42)), pi(v(Nat(1)), v(Nat(1)))))
    assertEquals(Bind(Binder.Pi, Sort(Nat(7)), Bind(Binder.Pi, Sort(Nat(42)), Sort(Nat(42)))),
                 b.derive().type)
  }
  @kotlin.test.Test fun dependentLookup() {
    val ctx = Context(Head(Nat.ZERO), Context(Sort(Nat(7)), null))
    val more = Context(Head(Nat(1)), ctx)
    assertEquals(Head(Nat(1)), v(Nat.ZERO).derive(ctx).type)
    assertEquals(Head(Nat(2)), v(Nat.ZERO).derive(more).type)
    assertEquals(Head(Nat(2)), v(Nat(1)).derive(more).type)
    assertEquals(Sort(Nat(7)), v(Nat(2)).derive(more).type)
  }
  @kotlin.test.Test fun equalityRetainsAnnotationsAndEta() {
    val arrow = pi(u(Nat.ZERO), u(Nat.ZERO))
    val short = lam(arrow, v(Nat.ZERO)).derive()
    val long  = lam(arrow, lam(u(Nat.ZERO), v(Nat(1))(v(Nat.ZERO)))).derive()
    assertEquals(short.type, long.type)
    assertNotEquals(short.term, long.term)
    assertNotEquals(lam(u(Nat.ZERO), v(Nat.ZERO)).eval(), lam(u(Nat(1)), v(Nat.ZERO)).eval())
  }
  @kotlin.test.Test fun rejectsInvalidSubterms() {
    val id = lam(u(Nat.ZERO), v(Nat.ZERO))
    val self = lam(u(Nat.ZERO), v(Nat.ZERO)(v(Nat.ZERO)))
    assertFailsWith<IllegalArgumentException> { lam(id, u(Nat.ZERO)).derive() }
    assertFailsWith<IllegalArgumentException> { pi(u(Nat.ZERO), id).derive() }
    assertFailsWith<IllegalArgumentException> { lam(u(Nat.ZERO), u(Nat(7)))(self).derive() }
    assertFailsWith<IllegalArgumentException> { self(self).derive() }
    assertFailsWith<IllegalArgumentException> { pi(u(Nat.ZERO), u(Nat.ZERO))(u(Nat.ZERO)).derive() }
    assertFailsWith<IllegalArgumentException> { lam(u(Nat.ZERO), v(Nat(1))).derive() }
  }
}
