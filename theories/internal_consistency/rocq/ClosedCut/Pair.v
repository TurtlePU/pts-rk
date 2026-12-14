(** A positive polynomial cons, with two bounded projection graphs. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Laws Carrier Stabilizer.
Import ListNotations FirstOrder FunctionalSyntax.
Definition cons {n} (x y:term n) := successor(addition(multiplication(addition x y)(addition x y))x).
Definition graph {n} (z x y:term n) := conjunction(less_equal x z)
 (conjunction(less_equal y z)(equal(cons x y)z)).
Definition projection {n} (first:bool) (z u:term n) :=
 existential(if first then graph(trename fsucc z)(trename fsucc u)(variable fzero)
                  else graph(trename fsucc z)(variable fzero)(trename fsucc u)).
Local Abbreviation mem := Carrier.member.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Theorem extend L {n} G (x y:term n) (cl:derives G(Virtual.closed(Laws.extend L))) (X:derives G(mem L x))(Y:derives G(mem L y)) :
 derives G(mem L(cons x y)).
Proof. apply Carrier.succ_member;[exact cl|].
 apply Carrier.add_member;[apply Carrier.mul_member;apply Carrier.add_member|];assumption. Qed.
Theorem written L {n} G (x y:term n) (X:derives G(mem L x))(Y:derives G(mem L y)) :
 derives G(graph(cons x y)x y).
Proof.
 pose proof(Carrier.underlying L _ _ X)as A;pose proof(Carrier.underlying L _ _ Y)as B.
 pose proof(Laws.apply_rule L G x y x y Laws.parts A B A B)as both.
 exact(conjunction_intro _ _ _ _ (lhs both)(conjunction_intro _ _ _ _ (rhs both)(equality_refl _ _ _))).
Qed.
Theorem nonzero L {n} G (x y:term n) (X:derives G(mem L x))(Y:derives G(mem L y)) :
 derives G(neg(equal(cons x y)zero)).
Proof. pose proof(Carrier.underlying L _ _ X)as A;pose proof(Carrier.underlying L _ _ Y)as B.
 exact(Laws.apply_rule L G x y x y Laws.positive A B A B). Qed.
Theorem components L {n} G (a b u v:term n)
 (A:derives G(mem L a))(B:derives G(mem L b))(C:derives G(mem L(cons a b)))
 (g:derives G(graph(cons a b)u v)) : derives G(conjunction(equal u a)(equal v b)).
Proof.
 pose proof(Carrier.downward L _ _ _ C (lhs g))as U;pose proof(Carrier.downward L _ _ _ C (lhs(rhs g)))as V.
 exact(implication_elim _ _ _ _ (Laws.apply_rule L G u v a b Laws.inject
   (Carrier.underlying L _ _ U)(Carrier.underlying L _ _ V)
   (Carrier.underlying L _ _ A)(Carrier.underlying L _ _ B))(rhs(rhs g))).
Qed.
Lemma project {n} (first:bool) G (z a b:term n) (p:derives G(graph z a b)) :
 derives G(projection first z(if first then a else b)).
Proof.
 destruct first;[apply(existential_intro _ _ _ b)|apply(existential_intro _ _ _ a)];
 unfold instantiate,graph,cons;cbn [fsubst tsubst fin_match];now rewrite !instance_shift_term.
Qed.
Lemma projection_instance {n} first (z x:term n) :
 instantiate(projection first(trename fsucc z)(variable fzero))x=projection first z x.
Proof.
 destruct first;unfold instantiate,projection,graph,cons;cbn [fsubst tsubst lift_sub fin_match];
 now rewrite !Uniform.Language.lift_tm,?instance_shift_term.
Qed.
Theorem read L {n} (first:bool) G (a b u:term n) (cl:derives G(Virtual.closed(Laws.extend L)))
 (A:derives G(mem L a))(B:derives G(mem L b)) :
 derives G(iff(projection first(cons a b)u)(equal u(if first then a else b))).
Proof.
 apply conjunction_intro;apply implication_intro.
 - eapply existential_elim;[exact(here_rule _ (projection first(cons a b)u))|].
   pose proof(extend L _ _ _ cl A B)as C.
   assert(inc:Moves.include G
    ((if first then graph(trename fsucc(cons a b))(trename fsucc u)(variable fzero)
       else graph(trename fsucc(cons a b))(variable fzero)(trename fsucc u))::
      map(frename fsucc)(projection first(cons a b)u::G)) fsucc).
   { intros F h;right;right;now apply in_map. }
   pose proof(Stabilizer.move (Stabilizer.carrier L) _ _ _ _ _ inc A)as AA.
   pose proof(Stabilizer.move (Stabilizer.carrier L) _ _ _ _ _ inc B)as BB.
   pose proof(Stabilizer.move (Stabilizer.carrier L) _ _ _ _ _ inc C)as CC.
   destruct first;[exact(lhs(components L _ _ _ _ _ AA BB CC (here_rule _ _)))|
                   exact(rhs(components L _ _ _ _ _ AA BB CC (here_rule _ _)))].
 - rewrite <-projection_instance. eapply equality_replace;[apply eq_sym_rule,here_rule|].
   rewrite projection_instance. apply under,project,(written L);assumption.
Qed.
Print Assumptions extend.
Print Assumptions read.
Print Assumptions nonzero.
