(** Run the two recursive sweep hypotheses on the exact pair of observed
    child outputs, and then select the matching constructor or contraction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepWitness ArithmeticUniformSweepChildren ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepEffects ArithmeticUniformSweepInduction ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformSweepBinary.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation payload:=ArithmeticUniformSweepWitness.payload.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation outputs:=ArithmeticUniformSweepChildren.outputs.
Local Abbreviation action:=ArithmeticUniformSweepInduction.action.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed.
Local Abbreviation pass:=ArithmeticUniformSweepInduction.pass.
Lemma first_ren k s f:rn f (first_flag k s)=first_flag k (ren f s).
Proof. destruct k as [[]|[]|[]];reflexivity. Qed.
Lemma second_ren k s f:rn f (second_flag k s)=second_flag k (ren f s).
Proof. destruct k as [[]|[]|[]];reflexivity. Qed.
Definition with_left G A p q d b v s u x y l h (laws:rules A) (S:site G A p q d (shape b v) s u)
 (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y))
 (L:derives G (payload A p d (s 1) (s 2) (s 4) (s 6) (first_flag (shape b v) s) x l h))
 (R:derives G (output A p d (next (node (shape b v)) (s 1)) (s 3) (s 5) (s 7) (second_flag (shape b v) s) y)):
 derives G (answer A p d (shape b v) s u).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact R|];intros K f rr j m right;rewrite answer_ren.
 pose proof (m _ D) as dd;rewrite ArithmeticParallelPassViewSyntax.details_rename in dd;pose proof (m _ L) as ll;rewrite ArithmeticUniformSweepWitness.payload_ren,first_ren in ll.
 rewrite next_rename,second_ren in right;eapply (ArithmeticUniformSweepEffects.choose K A (ren f p) (ren f q) (rn f d) b v (ren f s) (rn f u) (rn f x) (rn f y) (rn f l) rr (rn f h) j laws (lift _ _ _ _ _ _ _ _ _ _ m S) dd);apply and_intro;assumption.
Qed.
Definition both G A p q d b v s u x y (laws:rules A) (S:site G A p q d (shape b v) s u)
 (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (V:derives G (outputs A p d (shape b v) s x y)):
 derives G (answer A p d (shape b v) s u).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact (and_left _ _ _ V)|];intros K f l h m left;rewrite answer_ren.
 pose proof (m _ D) as dd;rewrite ArithmeticParallelPassViewSyntax.details_rename in dd;pose proof (m _ (and_right _ _ _ V)) as rr;rewrite ArithmeticUniformSweepWitness.output_ren,next_rename,second_ren in rr.
 rewrite first_ren in left;exact (with_left K A (ren f p) (ren f q) (rn f d) b v (ren f s) (rn f u) (rn f x) (rn f y) l h laws (lift _ _ _ _ _ _ _ _ _ _ m S) dd left rr).
Qed.
Definition ih A e k (s:fs):=And (action A e (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag k s))
 (action A e (s 0) (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s)).
Lemma action_ren A e d n t l g h f:rename_formula f (action A e d n t l g h)=action A (ren f e) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. exact (ArithmeticRankedOccurrenceInduction.test_rename (ArithmeticUniformSweepInduction.motive A) e d n t l g h f). Qed.
Lemma ih_ren A e k s f:rename_formula f (ih A e k s)=ih A (ren f e) k (ren f s).
Proof. unfold ih;cbn [rename_formula];rewrite !action_ren,first_ren,second_ren,next_rename;reflexivity. Qed.
Definition literal G A e b v s u x y (laws:rules A) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u)
 (D:derives G (details (pass e) (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (I:derives G (ih A e (shape b v) s)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 eapply both;[exact laws|exact S|exact D|].
 eapply (ArithmeticUniformSweepChildren.recurse G A e b v s x y (and_left _ _ _ (supplied0 S)) (parent S) (checked S) (cap S) (source_scoped S) (ArithmeticUniformSweepProvenance.descend A laws _ _ _ _ _ _ _ _ S));[eapply and_left;exact D|eapply and_left;eapply and_right;exact D|eapply and_left;exact I|eapply and_right;exact I].
Qed.
Theorem node_case G A e b v s u (laws:rules A) (S:site G A (fixed e) (pass e) (e 4) (shape b v) s u) (I:derives G (ih A e (shape b v) s)):
 derives G (answer A (fixed e) (e 4) (shape b v) s u).
Proof.
 pose (k:=shape b v);pose (z:=node k);pose proof (ArithmeticParallelPassNodeView.node G (pass e) z (s 1) (s 2) (s 3) u (and_left _ _ _ (and_right _ _ _ (supplied0 S))) ltac:(destruct b,v;exact (real S))) as view.
 eapply (ArithmeticParallelPassNodeAgreement.open_view _ _ _ _ _ _ _ _ view);intros K f m x y details0;rewrite answer_ren;pose proof (m _ I) as ii;rewrite ih_ren in ii.
 eapply (literal K A (ren f e) b v (ren f s) (rn f u) x y laws (lift _ _ _ _ _ _ _ _ _ _ m S) details0 ii).
Qed.
End ArithmeticUniformSweepBinary.
Print Assumptions ArithmeticUniformSweepBinary.node_case.
