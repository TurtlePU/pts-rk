(** Four fixed scratch tables suffice for every binder. The two outside
    tables are the caller's original lookup and receiving lookup tables. *)
From Stdlib Require Import List Lia.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptFundedLookup Require Tape.
From ManuscriptFormationGraph Require CutFrames.
From ManuscriptCutTip Require Scoped.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticScopeCarrier ArithmeticSerializationBounds
 ArithmeticShiftEnvelopes ArithmeticRawSubstitutionModelSyntax ArithmeticSubstitutionTransportCarrier ArithmeticTermTowerBounds
 ArithmeticSubstitutionModelRecovery ArithmeticProjectedInputPrice ArithmeticScopePolynomialRecovery ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation raw B R:=(model B R(Succ B)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition facts (e p:RoundLogic.env):=ArithmeticClauseInvariant.formulas[
 old p 0;old p 2;old p 4;old p 6;old p 8;old p 10;
 Le(ArithmeticScopeCarrier.scope_limit(p 0))(p 2);Le(ArithmeticRawSubstitutionModelSyntax.target(p 2))(p 4);
 Le(p 2)(p 4);Le(ArithmeticScopeCarrier.scope_limit(p 4))(p 6);
 Le(ArithmeticShiftEnvelopes.limit(p 6))(p 8);Le(ArithmeticSubstitutionTransportCarrier.limit(p 8))(p 10);
 Le(Workspace.price(p 8))(p 10);raw(Scoped.width(p 0))(p 12);raw(e 5)(e 6);
 Le(e 5)(p 10);Le(e 1)(p 0);Le(Scoped.width(p 0))(p 2);
 Le(ArithmeticShiftEnvelopes.limit(Scoped.width(p 0)))(p 8);Le(ArithmeticSubstitutionModelRecovery.size(p 2))(p 4);
 Le(ArithmeticSerializationBounds.limit(p 6))(p 8)].
Lemma facts_ren e p f:rename_formula f(facts e p)=facts(mapped(rn f)e)(mapped(rn f)p).
Proof. unfold facts,old;cbn [ArithmeticClauseInvariant.formulas rename_formula];rewrite !model_rename;cbn [rename_term].
 rewrite !ArithmeticScopeCarrier.scope_limit_rename,ArithmeticRawSubstitutionModelSyntax.target_rename,
 !ArithmeticShiftEnvelopes.limit_rename,ArithmeticSubstitutionTransportCarrier.limit_rename,
 ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticSerializationBounds.limit_rename,!Scoped.width_ren.
 unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition given:=Tape.Assumptions facts facts_ren.
Ltac get_at H n:=lazymatch n with O=>exact(and_left _ _ _ H)|S ?k=>let tail:=constr:(and_right _ _ _ H)in get_at tail k end.
Lemma unpack G e p (H:derives G(facts e p)):LookupBanks.banks G p.
Proof.
 constructor.
 - intros i m;destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];
   try (exfalso;cbn in m;lia);[get_at H 0|get_at H 1|get_at H 2|get_at H 3|get_at H 4|get_at H 5].
 - get_at H 6.
 - get_at H 7.
 - get_at H 8.
 - get_at H 9.
 - get_at H 10.
 - get_at H 11.
 - get_at H 12.
Qed.
Definition params W R b Q S n M U V X : RoundLogic.env:=fun j=>nth j
 [W;R;Scoped.width W;M;it 256 b;U;it 384 b;V;it 512 b;X;Q;S;M;n]Zero.
Lemma scoped G W b(space:derives G(Le(it 1024 W)b)):derives G(Le(Scoped.width W)b).
Proof. eapply transitive;[|exact space];eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (Scoped.width(Var 0)) G (fun _=>W) W (fun _=>reflexive _ _))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Lemma first G W:derives G(Le(ArithmeticScopeCarrier.scope_limit W)(Scoped.width W)).
Proof.
 assert(inc:derives G(Le W(Scoped.size W))).
 { unfold Scoped.size;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply transitive;[exact(ArithmeticScopeCarrier.field_limit G(Scoped.size W)W W inc inc)|].
 apply ArithmeticAdditionCancellation.extend_right.
Qed.
Lemma widen G b i j k (within:i+j<=k):derives G(Le(it i(it j b))(it k b)).
Proof. rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone,within. Qed.
Theorem pack G e n M U V X (src:derives G(raw(e 1)(e 2)))(dst:derives G(raw(e 5)(e 6)))
 (floor:derives G(Le(it 1024(e 1))(e 7)))(ceiling:derives G(Le(it 1024(e 7))(e 5)))
 (sm:derives G(raw(Scoped.width(e 1))M))(sub:derives G(raw(it 256(e 7))U))
 (scope:derives G(raw(it 384(e 7))V))(shift:derives G(raw(it 512(e 7))X)):
 derives G(facts e(params(e 1)(e 2)(e 7)(e 5)(e 6)n M U V X)).
Proof.
 pose(W:=e 1);pose(b:=e 7);pose(B:=Scoped.width W);pose(cb:=scoped G W b floor).
 assert(upper:forall i j,i<=j->derives G(Le(it i b)(it j b))) by(intros;apply ArithmeticTermTowerBounds.height_monotone;assumption).
 unfold facts;cbn [ArithmeticClauseInvariant.formulas params nth].
 repeat first[exact src|exact dst|exact sm|exact sub|exact scope|exact shift|apply first|apply reflexive|
  apply eq_reflexivity|apply and_intro].
 all:try exact(transitive _ _ _ _ cb(ArithmeticTermTowerBounds.increasing 256 G b)).
 all:try exact(transitive _ _ _ _ (widen G b 256 512 1024 ltac:(lia))ceiling).
 all:try exact(transitive _ _ _ _ (ArithmeticProjectedInputPrice.raw_cost G B b cb)(upper 153 256 ltac:(lia))).
 all:match goal with |-derives _ (Le (?op ?t) _)=>
  let bound:=fresh "bound" in pose proof(ArithmeticTermTowerBounds.expression_bound (op(Var 0)) G (fun _=>t) t(fun _=>reflexive _ _)) as bound;
  first[rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in bound|rewrite ArithmeticScopeCarrier.scope_limit_subst in bound|
    rewrite ArithmeticShiftEnvelopes.limit_subst in bound|rewrite ArithmeticSubstitutionTransportCarrier.limit_subst in bound|
    rewrite ArithmeticSerializationBounds.limit_subst in bound];eapply transitive;[exact bound|]
 end.
 all:first[eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact cb|apply upper;vm_compute;lia]|
  eapply widen;vm_compute;lia|eapply transitive;[|exact ceiling];apply widen;vm_compute;lia].
Qed.
Print Assumptions pack.
