(** Allocate all original tables inside the deduction before opening the
    physical product. Their widths depend on the source carrier alone. *)
From ManuscriptCutScope Require Board.
From ManuscriptCutTip Require Scoped.
From ManuscriptArithmeticPass Require PassFunding.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceModelWitnesses.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Definition compose G J K f g (m:mv G J f)(p:mv J K g):mv G K(fun i=>g(f i)).
Proof. intros A a;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply p,m,a. Qed.
Definition two G b c Z (use:forall J f,mv G J f->forall S T,derives J(raw(rn f b)S)->
 derives J(raw(rn f c)T)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(PassFunding.open_original G b);intros J f m S s _.
 eapply(PassFunding.open_original J(rn f c));intros K g v T t _.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K _ (compose _ _ _ _ _ m v)(rn g S)T).
 - change(derives J(raw(rn f b)S))in s;pose proof(v _ s)as r;rewrite model_rename in r;cbn [rename_term]in r;rewrite ArithmeticEquality.rename_term_comp in r;exact r.
 - rewrite <-ArithmeticEquality.rename_term_comp;exact t.
Qed.
Theorem allocate G W Z (use:forall J f,mv G J f->forall R S T,derives J(raw(Scoped.width(rn f W))R)->
 derives J(raw(Board.width(rn f W))S)->derives J(raw(Board.output(rn f W))T)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(PassFunding.open_original G(Scoped.width W));intros J f m R r _.
 eapply(two J(Board.width(rn f W))(Board.output(rn f W)));intros K g v S T s t.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K _ (compose _ _ _ _ _ m v)(rn g R)S T).
 - change(derives J(raw(rn f(Scoped.width W))R))in r;pose proof(v _ r)as p;rewrite model_rename in p;cbn [rename_term]in p;
   rewrite ArithmeticEquality.rename_term_comp,Scoped.width_ren in p;exact p.
 - rewrite Board.width_ren,ArithmeticEquality.rename_term_comp in s;exact s.
 - rewrite Board.output_ren,ArithmeticEquality.rename_term_comp in t;exact t.
Qed.
Print Assumptions allocate.
