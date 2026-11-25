(** Compare the pre- and post-substitution interfaces of a lambda. Both
    observations can use independently allocated rank and copy graphs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax
 ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionFrame
 ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionRequest ArithmeticRankedGradeFunctionality ArithmeticStampCopyStorage ArithmeticStampCopyProgram
 ArithmeticRetainedLambdaGrades ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticUniformRankedNodes ArithmeticStampCopyInspection
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLambdaCopyInterface.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation rn:=rename_term.
Local Abbreviation bind:=binder_stamp.
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation res:=ArithmeticRankedSubstitutionFrame.resources.
Local Abbreviation input:=ArithmeticRankedSubstitutionSyntax.input.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation tables:=ArithmeticStampCopyStorage.tables.
Local Abbreviation copied:=ArithmeticStampCopyProgram.copied.
Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition original G p q s d m A t label v al bl ag bg dom ah bh (M:derives G (model_at p))(Q:derives G (models q))
 (H:derives G (view q d m A t label v al bl ag bg dom ah bh))(B:right G (Binder true) p s)
 (E:derives G (Eq (source (Binder true) s)(lam A t)))(L:derives G (Eq (stamp (Binder true) s) label)):derives G (And (Eq dom (s 10))(Eq bg (s 7))).
Proof.
 pose proof (transitivity _ _ _ _ L (and_left _ _ _ H)) as pair;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ pair)) as label_eq.
 pose proof (binary_second _ _ _ _ _ _ E) as term_eq.
 apply and_intro;[apply symmetry;eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.first;exact pair|].
 eapply (ArithmeticRankedGradeFunctionality.unique G (pars q) p d (Succ m)(s 0)(Succ(s 1)) t bl bg bh (s 7)(s 9));[get Q|exact M|eapply and_left;eapply and_left;do 2 eapply and_right;exact H|].
 eapply ArithmeticFactTransport.transport;[|exact B];repeat first [split|exact tt|apply eq_reflexivity|exact term_eq|exact label_eq].
Qed.
Theorem compare G p q q0 d n A t l g h k j m x B u V C W R b d0 n0 v0 a0 b0 x0 y0 i0 h0 j0 d1 v1 a1 b1 x1 y1 i1 h1 j1
 (M:derives G (model_at p))(T:tables G p)(F:res G p)(O:derives G (entry p d n (lam A t) l g h))
 (I:derives G (input p d n (lam A t) l k j m x (lam B u)))
 (Q:derives G (models q))(Q0:derives G (models q0))
 (H0:derives G (view q0 d0 n0 A t l v0 a0 b0 x0 y0 i0 h0 j0))(H1:derives G (view q d1 m B u b v1 a1 b1 x1 y1 i1 h1 j1))
 (C0:derives G (cm V R (Succ W) C))(W0:derives G (raw W R (Succ W)))(H:derives G (copied C V (p 11) k (lam A t) l b)):
 derives G (And (Eq i0 i1)(Eq y0 y1)).
Proof.
 eapply (ArithmeticStampCopyInspection.observe G p d n (lam A t) l g h k j m x (lam B u));[exact M|exact F|exact O|exact I|].
 intros J f tag s mv S et el eg;rewrite binary_rename in et,S;destruct tag as [[]|[]|[]];try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose (w:=ren f p);pose proof (ArithmeticRankedOccurrenceInduction.lift_model G p J f mv M) as src.
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq;pose proof (mv _ Q0) as qq0;rewrite ArithmeticUniformStampObservers.models_ren in qq0.
 pose proof (mv _ H0) as hh0;rewrite ArithmeticUniformLambdaView.parts_ren in hh0;pose proof (mv _ H1) as hh1;rewrite ArithmeticUniformLambdaView.parts_ren in hh1.
 pose proof (ArithmeticRankedSubstitutionFrame.premises (ArithmeticRankedSubstitutionRequest.node S)) as rows;destruct rows as [pr1 pr2].
 pose proof (original J w (ren f q0) s _ _ _ _ _ _ _ _ _ _ _ _ _ src qq0 hh0 pr2 et el) as before.
 pose proof (mv _ H) as actual;rewrite ArithmeticStampCopyProgram.copied_rename,binary_rename in actual.
 assert (cp:derives J (copied (rn f C)(rn f V)(w 11)(rn f k)(source (Binder true) s)(stamp (Binder true) s)(rn f b))).
 { eapply ArithmeticFactTransport.transport;[|exact actual];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 pose proof (mv _ C0) as graph;rewrite ArithmeticStampCopyProgram.model_rename in graph;pose proof (mv _ W0) as raw0;rewrite ArithmeticCheckerFacts.model_rename in raw0.
 pose proof (ArithmeticRetainedLambdaGrades.at_node J w (ren f q) s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src (ArithmeticStampCopyStorage.lift _ _ _ _ mv T) S qq graph raw0 cp hh1) as after.
 cbn [rename_formula];apply and_intro;eapply transitivity;[eapply and_left;exact before|eapply and_left;exact after|eapply and_right;exact before|eapply and_right;exact after].
Qed.
End ArithmeticLambdaCopyInterface.
Print Assumptions ArithmeticLambdaCopyInterface.compare.
