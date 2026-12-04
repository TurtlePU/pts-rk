(** Table and proof witnesses are bounded separately. The five outer digits
    are length, preceding digit, raw table, height table, and tagger. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBoundedDigits ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticTermTowerBounds ArithmeticBoundedDigitSubstitution.
From ManuscriptPassRounds Require RoundLogic.
From SourceInduction Require SourceLengths.
From ManuscriptFormationOffer Require Measured.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptFormationHeight Require Depth.
From ManuscriptWeakPrice Require Price.
From ManuscriptLookupFull Require Rows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFaithfulPrefix Require Stage Fixed Select.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition bound(t:env):=Add(Stage.bound t)(t 0).
Definition board(t:env)l q:=And(digit(t 14)(t 13)(SourceLengths.index 814(t 15)l)q)
 (And(Le(t 20)q)(Le(ArithmeticTermTowerBounds.iterate Price.scope_levels q)(t 0))).
Definition data(t:env) tags d D X c (a:env):=And(board t(a 0)(a 1))
 (And(Select.models(Fixed.params t tags(a 1)(a 2)(a 3)(a 4)d D X c))
 (Fixed.packet(Fixed.params t tags(a 1)(a 2)(a 3)(a 4)d D X c))).
Definition template:=data(fun i=>Var(10+i))(Var 5)(Var 6)(Var 7)(Var 8)(Var 9)Var.
Definition result t tags d D X c:=RoundLogic.locals 5(bound t)template[tags;d;D;X;c]t.
Lemma literal t tags d D X c a:RoundLogic.call template(RoundLogic.front 5 a++[tags;d;D;X;c])t=data t tags d D X c a.
Proof.
 unfold RoundLogic.call at 1;unfold template,data,board,Select.models,Fixed.packet;cbn [subst_formula];
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!ArithmeticHornModelSubstitution.original_model_subst,
 !Depth.model_sub,!Rows.tags_sub,ArithmeticScopeCarrier.scope_limit_subst,RoundLogic.locals_sub;
 unfold SourceLengths.index,Workspace.price,Fixed.bound,Measured.charge,Fixed.params;cbn[subst_term];
 rewrite ArithmeticCallSyntax.numeral_subst,!ArithmeticTermTowerBounds.iterate_subst,!TagPackets.ceiling_sub;reflexivity.
Qed.
Lemma moved t tags d D X c f:rename_formula f(result t tags d D X c)=result(act f t)(rn f tags)(rn f d)(rn f D)(rn f X)(rn f c).
Proof. unfold result;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma put G t tags d D X c l q R H K (a:=fun i=>nth i[l;q;R;H;K]Zero)
 (ls:derives G(Le l(Stage.bound t)))(qs:derives G(Le q(t 0)))
 (rs:derives G(Le R(t 0)))(hs:derives G(Le H(t 0)))(ks:derives G(Le K(t 0)))
 (rows:derives G(data t tags d D X c a)):derives G(result t tags d D X c).
Proof. eapply(RoundLogic.introduce G 5 _ template _ _ a).
 - intros [|[|[|[|[|i]]]]] lt;try lia;unfold a;cbn[nth].
   all:first[exact(transitive _ _ _ _ ls(ArithmeticAdditionCancellation.extend_right _ _ _))|
   eapply transitive;[first[exact qs|exact rs|exact hs|exact ks]|apply ArithmeticDigitBounds.extend_left]].
 - rewrite literal;exact rows.
Qed.
Theorem read G t tags d D X c Z (old:derives G(result t tags d D X c))
 (use:forall J f,mv G J f->forall a,derives J(data(act f t)(rn f tags)(rn f d)(rn f D)(rn f X)(rn f c)a)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 5 _ _ _ _ _ old);intros J f m a fits written;cbn[map]in written;rewrite literal in written;exact(use _ _ m _ written). Qed.
