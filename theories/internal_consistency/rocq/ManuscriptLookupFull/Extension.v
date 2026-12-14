(** The same two bounded output tables as Lookup.result, with a priced tag
    witness on the very proof that certifies the chosen formation height. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticScopeCarrier ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptLookupPublish Require Cost Publish Repack.
From ManuscriptLookupFull Require Rows Mark.
From ManuscriptStandaloneWeak Require Input Site Lookup Receipt.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationOperator Require Packet Reserve.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Definition body W V j c S H:=And(model W S(Succ W))(And(Depth.model V H)(Rows.packet W S V H j c)).
Definition template:=body(Var 2)(Var 3)(Var 4)(Var 5)(Var 0)(Var 1).
Definition result W V j c:=RoundLogic.locals 2(Rows.limit V)template[W;V;j;c](fun _=>Zero).
Lemma literal W V j c a:RoundLogic.call template(RoundLogic.front 2 a++[W;V;j;c])(fun _=>Zero)=body W V j c(a 0)(a 1).
Proof. unfold RoundLogic.call,template,body;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,Depth.model_sub,Rows.sub;reflexivity. Qed.
Lemma small W V j c:bounded(result W V j c).
Proof. apply RoundLogic.locals_bounded;unfold template,body;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[apply(ArithmeticLeastModelSubstitution.least_bounded _ _ _ (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _))|apply Rows.small]. Qed.
Lemma moved W V j c f:rename_formula f(result W V j c)=result(rn f W)(rn f V)(rn f j)(rn f c).
Proof. unfold result;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Theorem from_receipt G W V n D t T cap parent (fund:le G(Workspace.price W)V)(clock:le G cap parent)
 (receipt:derives G(Receipt.result W V(tj n D t T)cap)):derives G(result W V(tj n D t T)parent).
Proof.
 eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ receipt);intros J f m a fits data;cbn [map]in data;rewrite Receipt.literal in data.
 rewrite moved. eapply(RoundLogic.introduce J 2 _ template _ _ a fits);rewrite literal.
 pose(raw:=and_left _ _ _ data);pose(dim:=and_left _ _ _(and_right _ _ _ data)).
 apply and_intro;[exact raw|apply and_intro;[exact dim|]].
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ (and_right _ _ _(and_right _ _ _ data)));
 intros I u p h act tr dep paid;rewrite Rows.moved.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename.
 cbn [map]in tr;rewrite !ArithmeticTypedSourceTreeViews.tj_rename in tr.
 pose proof(act _ raw)as src;rewrite model_rename in src.
 pose proof(m _ fund)as ff;cbn [rename_formula]in ff;unfold Workspace.price in ff;rewrite ArithmeticTermTowerBounds.iterate_rename in ff.
 pose proof(act _ ff)as room;cbn [rename_formula]in room;rewrite ArithmeticTermTowerBounds.iterate_rename in room.
 exact(Mark.at_key _ _ _ _ _ _ _ _ _ _ _ _ room src tr dep(transitive _ _ _ _ paid(act _ (m _ clock)))).
Qed.
Theorem forget G W V n D t g c z (wv:le G W V)(room:le G(ArithmeticScopeCarrier.scope_limit(Rows.limit V))z)
 (full:derives G(result W V(tj n D t(U g))c)):derives G(Reserve.typed z n D t c).
Proof.
 apply(Reserve.put G z n D t c(Rows.limit V)room).
 eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ full);intros J f m v bounds data;cbn [map]in data;rewrite literal in data.
 pose(raw:=and_left _ _ _ data);pose(dim:=and_left _ _ _(and_right _ _ _ data)).
 eapply(Rows.read _ _ _ _ _ _ _ _ (and_right _ _ _(and_right _ _ _ data)));intros I u a fields bill vals.
 rewrite !Packet.moved. pose proof(a _ raw)as src;rewrite model_rename in src. pose proof(a _ dim)as dst;rewrite Depth.model_ren in dst.
 pose(record:=and_left _ _ _ vals);pose proof(and_left _ _ _ record)as tr.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in tr.
 exact(Repack.same_key _ _ _ _ _ _ _ _ _ _ _ _ src dst(a _ (m _ wv))(a _ (bounds 0 ltac:(lia)))(a _ (bounds 1 ltac:(lia)))tr
 (and_left _ _ _(and_right _ _ _ record))(and_right _ _ _(and_right _ _ _ record))).
Qed.
Print Assumptions small.
Print Assumptions from_receipt.
Print Assumptions forget.
