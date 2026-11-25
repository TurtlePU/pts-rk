(** Transport the replacement and its own sorted classifier through one
    actual projected binder shift. Both normality judgments are retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceWeakening ArithmeticTypedSourceTransfer
 ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftWitnesses ArithmeticTypingShiftHeads ArithmeticTypingShift ArithmeticTypedInsertion
 ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticFormulaActions ArithmeticShiftOutputSyntax ArithmeticDomainSyntax ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelSyntax ArithmeticTypingShiftModelLimits
 ArithmeticTypingShiftModelBudget ArithmeticTermTowerBounds ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticProjectedBinderWeakening.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation ti:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation nf:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition typed P n D x A:=And (typing P n D x A) (normal P n x).
Definition source P n D x A U g gv c cv:=And (typed P n D x A) (And (typed P n D A (srt g)) (And (raw P Natural [g;gv])
 (And (typed P n D U (srt c)) (raw P Natural [c;cv])))).
Definition target P n D U x A g Z:=And (raw P Shift [Zero;A;Z])
 (And (typed P (Succ n)(extend D U) x Z) (typed P (Succ n)(extend D U) Z (srt g))).
Lemma typed_ren P n D x A f:rename_formula f (typed P n D x A)=typed (rename_parameters f P)(rn f n)(rn f D)(rn f x)(rn f A).
Proof. unfold typed;cbn [rename_formula];rewrite typing_rename,normal_rename;reflexivity. Qed.
Lemma source_ren P n D x A U g gv c cv f:rename_formula f (source P n D x A U g gv c cv)=
 source (rename_parameters f P)(rn f n)(rn f D)(rn f x)(rn f A)(rn f U)(rn f g)(rn f gv)(rn f c)(rn f cv).
Proof. unfold source;cbn [rename_formula];rewrite !typed_ren,!fact_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma target_ren P n D U x A g Z f:rename_formula f (target P n D U x A g Z)=
 target (rename_parameters f P)(rn f n)(rn f D)(rn f U)(rn f x)(rn f A)(rn f g)(rn f Z).
Proof. unfold target;cbn [rename_formula];rewrite !typed_ren,fact_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition source_up G P Q n D x A U g gv c cv (I:derives G (inc P Q)) (H:derives G (source P n D x A U g gv c cv)):
 derives G (source Q n D x A U g gv c cv).
Proof.
 pose proof (and_left _ _ _ H) as tx;pose proof (and_left _ _ _ (and_right _ _ _ H)) as ta.
 assert (tu:derives G (typed P n D U (srt c))) by (get H).
 unfold source;apply and_intro;[|apply and_intro;[|apply and_intro;[|apply and_intro]]].
 - apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ti _ I (and_left _ _ _ tx))|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I (and_right _ _ _ tx))].
 - apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ti _ I (and_left _ _ _ ta))|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I (and_right _ _ _ ta))].
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get H.
 - apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ti _ I (and_left _ _ _ tu))|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I (and_right _ _ _ tu))].
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get H.
Qed.
Definition target_up G P Q n D U x A g Z (I:derives G (inc P Q)) (H:derives G (target P n D U x A g Z)):
 derives G (target Q n D U x A g Z).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as tx;pose proof (and_right _ _ _ (and_right _ _ _ H)) as ta.
 apply and_intro;[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ I);get H|apply and_intro;apply and_intro].
 - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ti _ I (and_left _ _ _ tx)).
 - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I (and_right _ _ _ tx)).
 - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ti _ I (and_left _ _ _ ta)).
 - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I (and_right _ _ _ ta)).
Qed.
Definition at_shifts G F n D x A U y Z g gv c cv (M:derives G (ArithmeticTypingShiftSetup.conditions F))
 (H:derives G (source (src F) n D x A U g gv c cv)) (Y:derives G (ArithmeticTypedSourceWeakening.shift F x y))
 (T:derives G (ArithmeticTypedSourceWeakening.shift F A Z)):derives G (target (dst F) n D U y A g Z).
Proof.
 pose proof (and_left _ _ _ H) as tx;pose proof (and_left _ _ _ (and_right _ _ _ H)) as ta.
 assert (tu:derives G (typed (src F) n D U (srt c))) by (get H).
 assert (nc:derives G (raw (src F) Natural [c;cv])) by (get H).
 assert (ng:derives G (raw (src F) Natural [g;gv])) by (get H).
 pose proof (and_left _ _ _ (ArithmeticTypedInsertion.construct G F n D U c cv M (and_left _ _ _ tu) (and_right _ _ _ tu) nc)) as I.
 pose proof (ArithmeticTypingShiftWitnesses.classifier G F n D A g gv Zero M (zero _ _) (and_left _ _ _ ta) ng) as sg.
 apply and_intro;[exact (ArithmeticTypingShiftCarrier.shifted_fact G F Shift _ M T)|apply and_intro;apply and_intro].
 - eapply and_right;exact (ArithmeticTypingShift.typing_transport _ _ _ _ _ _ _ _ _ _ M (and_left _ _ _ tx) I Y T).
 - exact (ArithmeticTypingShiftHeads.normal_preserved _ _ _ _ _ _ M (zero _ _) (and_right _ _ _ tx) Y).
 - eapply and_right;exact (ArithmeticTypingShift.typing_transport _ _ _ _ _ _ _ _ _ _ M (and_left _ _ _ ta) I T sg).
 - exact (ArithmeticTypingShiftHeads.normal_preserved _ _ _ _ _ _ M (zero _ _) (and_right _ _ _ ta) T).
Qed.
Definition computed G F Q n D x A U y g gv c cv X (M:derives G (ArithmeticTypingShiftSetup.conditions F))
 (O:derives G (inc (dst F) Q)) (H:derives G (source (src F) n D x A U g gv c cv))
 (Y:derives G (ArithmeticTypedSourceWeakening.shift F x y))
 (use:forall J f Z,ext G J f->derives J (target (rename_parameters f Q)(rn f n)(rn f D)(rn f U)(rn f y)(rn f A)(rn f g) Z)->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ H))) as ta.
 eapply ex_elim;[exact (ArithmeticTypingShiftCarrier.subject_shift G F n D A (srt g) Zero M (zero _ _) ta)|].
 match goal with |-derives (?V::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G V);pose proof (and_right _ _ _ (and_right _ _ _ (here K V))) as z end.
 apply (use _ Datatypes.S (Var 0) m);eapply target_up;[pose proof (m _ O) as o;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticTypedSourceWeakening.target_rename in o;exact o|].
 eapply (at_shifts _ (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S F) (rn Datatypes.S n)(rn Datatypes.S D)(rn Datatypes.S x)(rn Datatypes.S A)(rn Datatypes.S U)(rn Datatypes.S y)(Var 0)(rn Datatypes.S g)(rn Datatypes.S gv)(rn Datatypes.S c)(rn Datatypes.S cv)).
 - pose proof (m _ M) as h;rewrite ArithmeticTypingShiftSetup.conditions_rename in h;exact h.
 - pose proof (m _ H) as h;rewrite source_ren,ArithmeticTypedSourceWeakening.source_rename in h;exact h.
 - pose proof (m _ Y) as h;unfold ArithmeticTypedSourceWeakening.shift in h;rewrite fact_rename in h;exact h.
 - exact z.
Qed.
Definition price B:=it 197 B.
Lemma price_ren B f:rn f (price B)=price (rn f B). Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Definition output_room F B:=And (Le (ArithmeticTypingShiftSetup.out_bound F)(price B))(Le (ArithmeticTypingShiftSetup.out_aux_bound F)(price B)).
Definition canonical_room G B R T S P L H C O A F I:derives G (output_room (ArithmeticTypingShiftModelLimits.instance B R T S P L H C O A F I) B).
Proof.
 pose proof (ArithmeticTypingShiftModelBudget.carrier_budget G B) as cap;rewrite ArithmeticTypingShiftModelBudget.carrier_height_exact in cap.
 change (derives G (And (Le (ArithmeticTypingShiftModelLimits.output_limit B)(price B))(Le (ArithmeticTypingShiftModelLimits.typing_limit B)(price B)))).
 apply and_intro;eapply transitive;[|exact cap| |exact cap];unfold ArithmeticTypingShiftModelLimits.model_limit;ArithmeticTypingShiftModelLimits.sum_cover.
Qed.
Definition frame_tail G B R T X (H:derives G (ArithmeticTypingShiftModelSyntax.package B R T))
 (use:forall J f F,ext G J f->ArithmeticTypingShiftSetup.src_bound F=rn f B->derives J (output_room F (rn f B))->
 derives J (ArithmeticTypingShiftSetup.conditions F)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise.
 eapply (use _ (fun i=>9+i) (ArithmeticTypingShiftModelLimits.instance (ArithmeticClauseFormula.up 9 B) (ArithmeticClauseFormula.up 9 R) (ArithmeticClauseFormula.up 9 T)
 (Var 8)(Var 7)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)));[apply ArithmeticSourceModelWitnesses.under_block|reflexivity|apply canonical_room|apply here].
Qed.
Definition frame G B X (use:forall J f F,ext G J f->ArithmeticTypingShiftSetup.src_bound F=rn f B->derives J (output_room F (rn f B))->
 derives J (ArithmeticTypingShiftSetup.conditions F)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypingShiftAllModels.construct G B)];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?V::?K) _=>pose (v:=ArithmeticSourceModelWitnesses.under_block 2 G (ArithmeticTypingShiftAllModels.storage B) V) end.
 eapply (frame_tail _ (ArithmeticClauseFormula.up 2 B)(Var 1)(Var 0));[apply here|];intros J f F m eq out hm;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>f(2+i)) F (ArithmeticSourceStageSelection.compose _ _ _ _ _ v m));[| |exact hm];
 unfold ArithmeticClauseFormula.up in eq,out;rewrite ArithmeticEquality.rename_term_comp in eq,out;assumption.
Qed.
Definition available P Q W B:=And (conditions P) (And (conditions Q) (And (Le (syntax_bound P) B) (And (Le (normal_bound P) B)
 (And (Le W B)(And (Le (price B) (syntax_bound Q)) (Le (price B) (normal_bound Q))))))).
Lemma available_ren P Q W B f:rename_formula f (available P Q W B)=available (rename_parameters f P)(rename_parameters f Q)(rn f W)(rn f B).
Proof. unfold available;cbn [rename_formula];rewrite !conditions_rename,price_ren;reflexivity. Qed.
Theorem observe G P Q W R B n D x A U y g gv c cv X
 (C:derives G (available P Q W B)) (M:derives G (model W R (Succ W)))
 (H:derives G (source P n D x A U g gv c cv)) (Y:derives G (fact R (Succ W) Shift [Zero;x;y]))
 (use:forall J f Z,ext G J f->derives J (target (rename_parameters f Q)(rn f n)(rn f D)(rn f U)(rn f y)(rn f A)(rn f g) Z)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (frame G B);intros J f F m base space mf;pose (P':=rename_parameters f P);pose (Q':=rename_parameters f Q).
 pose proof (m _ C) as room;rewrite available_ren in room.
 assert (CP:derives J (conditions P')) by (get room). assert (CQ:derives J (conditions Q')) by (get room).
 assert (I:derives J (inc P' (src F))).
 { apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ CP)|apply and_intro].
   - apply and_intro;[exact (ArithmeticTypingShiftSetup.source_original _ _ mf)|exact (ArithmeticTypingShiftSetup.source_auxiliary _ _ mf)].
   - change (derives J (And (Le (syntax_bound P') (ArithmeticTypingShiftSetup.src_bound F))(Le (normal_bound P') (ArithmeticTypingShiftSetup.src_bound F))));rewrite base;apply and_intro;get room. }
 assert (O:derives J (inc (dst F) Q')).
 { apply and_intro;[apply and_intro;[exact (ArithmeticTypingShiftSetup.target_original _ _ mf)|exact (ArithmeticTypingShiftSetup.target_auxiliary _ _ mf)]|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ CQ)|]].
   apply and_intro;eapply transitive;[eapply and_left;exact space|get room|eapply and_right;exact space|get room]. }
 pose proof (m _ H) as hh;rewrite source_ren in hh.
 assert (Y':derives J (ArithmeticTypedSourceWeakening.shift F (rn f x)(rn f y))).
 { eapply (ArithmeticModelCarrier.original_fact J (rn f W) (ArithmeticTypingShiftSetup.shift_bound F) (rn f R) (ArithmeticTypingShiftSetup.shift_table F) Shift [Zero;rn f x;rn f y]).
   - eapply transitive;[|exact (ArithmeticTypingShiftCarrier.replacement_shift_bound _ _ mf)].
     eapply transitive;[|exact (ArithmeticTypingShiftCarrier.source_replacement_bound _ _ mf)];rewrite base;get room.
   - pose proof (m _ M) as mm;rewrite model_rename in mm;exact mm.
   - exact (ArithmeticTypingShiftSetup.shift_original _ _ mf).
   - pose proof (m _ Y) as yy;rewrite fact_rename in yy;exact yy. }
 eapply (computed J F Q' (rn f n)(rn f D)(rn f x)(rn f A)(rn f U)(rn f y)(rn f g)(rn f gv)(rn f c)(rn f cv));
 [exact mf|exact O|exact (source_up _ _ _ _ _ _ _ _ _ _ _ _ I hh)|exact Y'|].
 intros K h Z mh out;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>h(f i)) Z (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh)).
 unfold Q' in out;unfold rename_parameters in out;rewrite map_parameters_compose in out.
 unfold rename_parameters;rewrite <- (map_parameters_ext Q (fun t=>rn h (rn f t)) (rn (fun i=>h(f i))) (fun z=>ArithmeticEquality.rename_term_comp z h f)).
 rewrite !ArithmeticEquality.rename_term_comp in out;exact out.
Qed.
End ArithmeticProjectedBinderWeakening.
Print Assumptions ArithmeticProjectedBinderWeakening.observe.
