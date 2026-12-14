(** Scope and unary raw Code for the full declaration designated by the
    selected original formation, in the lookup writer's own raw table. *)
From Stdlib Require Import List.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticScopeSerialization ArithmeticSerializationBounds
 ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptShiftOlder Require Source.
From ManuscriptArithmeticDecoration Require TagPackets TagInductionRules Storage SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation raw W P:=(model W P(Succ W)).
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition cost q:=Add(Source.width q)(ArithmeticSerializationBounds.limit(Source.width q)).
Definition levels:=ArithmeticTermTowerBounds.height(cost(Var 0)).
Lemma width_sub q s:subst_term s(Source.width q)=Source.width(subst_term s q).
Proof. unfold Source.width;rewrite ArithmeticScopeCarrier.scope_limit_subst,TagPackets.ceiling_sub;reflexivity. Qed.
Lemma paid G q:le G(cost q)(it levels q).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound (cost(Var 0))G(fun _=>q)q(fun _=>reflexive _ _))as v.
 change(le G(Add(subst_term(fun _=>q)(Source.width(Var 0)))
  (subst_term(fun _=>q)(ArithmeticSerializationBounds.limit(Source.width(Var 0)))))(it levels q))in v.
 rewrite ArithmeticSerializationBounds.limit_subst,!width_sub in v;exact v. Qed.
Definition domain W P n A:=And(row W P Scope[n;A])(row W P Code[A]).
Theorem rows G t tags d C T A g n W P (source:derives G(raw(t 0)(t 1)))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(t 0))tags))(dest:derives G(raw W P))
 (num:derives G(row(t 0)(t 1)Natural[d;n]))(choice:FormationChoice.selected G t tags d C T A g)
 (room:le G(it levels(t 0))W):derives G(domain W P n A).
Proof.
 destruct choice as [p ac marks h formed measured hp].
 pose(tree:=and_left _ _ _ formed). pose(tag:=and_right _ _ _(and_right _ _ _ formed)).
 pose(fee:=transitive _ _ _ _(paid G(t 0))room).
 pose(lo:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G _ _)fee).
 pose(hi:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G _ _)fee).
 eapply(OriginalPackets.at_model G(Source.width(t 0)));intros J f R m _ mid.
 rewrite Source.width_ren in mid. pose proof(m _ source)as src;pose proof(m _ dest)as out;rewrite model_rename in src,out.
 pose proof(m _ tagger)as tags0;rewrite TagInductionRules.model_ren in tags0.
 pose proof(m _ num)as dn;pose proof(m _ tree)as tr;rewrite fact_rename in dn,tr;cbn [map rn]in dn,tr.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tr.
 pose proof(m _ tag)as selected;rewrite TagPackets.formula_ren in selected.
 pose(sc:=and_left _ _ _(Source.scopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ src tags0 mid(reflexive _ _)tr dn selected)).
 pose proof(m _ lo)as grow;pose proof(m _ hi)as serial;cbn [rename_formula]in grow,serial.
 rewrite Source.width_ren in grow;rewrite ArithmeticSerializationBounds.limit_rename,Source.width_ren in serial.
 unfold domain;cbn [rename_formula];rewrite !fact_rename.
 exact(and_intro _ _ _ (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow mid out sc)
 (ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ mid out serial sc)).
Qed.
Definition code G t tags d C T A g n W P src tagger dest num choice room :=
 and_right _ _ _ (rows G t tags d C T A g n W P src tagger dest num choice room).
Eval vm_compute in levels.
Print Assumptions code.
