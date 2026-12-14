(** Install actual full and label wires on the selected proof, inside the
    existing receipt ceiling for the weakening depth table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticEquality ArithmeticIteratedEnvironmentBounds ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets Storage RuleStorage SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationOperator Require Staged.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptLookupFull Require Rows.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Lemma ceiling G W:le G(Storage.ceiling W)(Workspace.price W).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (Storage.ceiling(Var 0)) G(fun _=>W)W(fun _=>reflexive G W))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Theorem choose G W R V p n D t T Z (raw:derives G(model W R(Succ W)))(fund:le G(Workspace.price W)V)
 (source:derives G(tree W R p(tj n D t T)))
 (use:forall J f,mv G J f->forall K full marks,le J K(Rows.limit(rn f V))->
 le J full(rn f V)->le J marks(rn f V)->derives J(Rows.tags(rn f W)K)->
 derives J(TagPackets.ready_formula(rn f W)K(rn f p)full marks)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(fits:=transitive _ _ _ _ (ceiling G W)fund).
 eapply(Allocation.tags G W);intros J f K mf kfits model0.
 pose proof(mf _ raw)as src;rewrite model_rename in src.
 pose proof(mf _ source)as row;rewrite fact_rename in row;cbn [map]in row;rewrite ArithmeticTypedSourceTreeViews.tj_rename in row.
 pose proof(mf _ fits)as width;cbn [rename_formula]in width;rewrite TagPackets.ceiling_ren in width.
 pose(lim:=transitive _ _ _ _ kfits (ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ width)).
 eapply(TagPackets.open_packet _ _ _ _ _ (TagInduction.typing _ _ _ _ _ _ _ _ _ src model0 row));intros I g mg full marks ready.
 destruct ready as [tag fd fm].
 pose proof(mg _ model0)as tagger;rewrite TagInductionRules.model_ren in tagger.
 pose proof(mg _ width)as w;cbn [rename_formula]in w;rewrite TagPackets.ceiling_ren in w.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Allocation.compose _ _ _ _ _ mf mg)(rn g K)full marks).
 - rewrite <-(ArithmeticEquality.rename_term_comp V g f);exact(mg _ lim).
 - rewrite <-(ArithmeticEquality.rename_term_comp V g f);exact(transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1 tag) w).
 - rewrite <-(ArithmeticEquality.rename_term_comp V g f);exact(transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 2 tag) w).
 - rewrite <-(ArithmeticEquality.rename_term_comp W g f);exact tagger.
 - rewrite !ArithmeticEquality.rename_term_comp in tag;rewrite ArithmeticEquality.rename_term_comp in fd,fm;exact(and_intro _ _ _ tag(and_intro _ _ _ fd fm)).
Qed.
Theorem at_key G W R V H n D t T c p h (fund:le G(Workspace.price W)V)(raw:derives G(model W R(Succ W)))
 (source:derives G(tree W R p(tj n D t T)))(measured:derives G(Depth.tree V H p h))(paid:le G h c):
 derives G(Rows.packet W R V H(tj n D t T)c).
Proof.
 pose(wv:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)fund).
 pose(pfit:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 source)wv).
 pose(hfit:=Workspace.field _ _ _ _ _ 1 measured).
 eapply(choose _ _ _ _ _ _ _ _ _ _ raw fund source);intros J f m K full marks kb fb mb tags ready.
 rewrite Rows.moved. pose(a:=fun i=>nth i[rn f p;rn f h;K;full;marks] Zero).
 apply(Rows.put _ _ _ _ _ _ _ a).
 - intros [|[|[|[|[|i]]]]] valid;try lia;cbn [a nth];first[exact kb|eapply transitive;
     [first[exact(m _ pfit)|exact(m _ hfit)|exact fb|exact mb]|apply Staged.store_floor]].
 - pose proof(m _ source)as tr;rewrite fact_rename in tr.
   pose proof(m _ measured)as ht;unfold Depth.tree,Depth.row in ht;rewrite fact_rename in ht.
   apply and_intro;[exact(and_intro _ _ _ tr(and_intro _ _ _ ht(m _ paid)))|exact(and_intro _ _ _ tags ready)].
Qed.
Print Assumptions choose.
Print Assumptions at_key.
