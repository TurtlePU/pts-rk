(** Open the precise uniform decoration of a returned lambda. Its literal
    binder grade and body grade are read on the same body stamp that checks
    the bound variable, independently of the old function's head. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticGuardedStampProgram ArithmeticGuardedStampViews ArithmeticSelectedStampProgram ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformLambdaView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation ceil:=ArithmeticUniformStampObservers.ceiling_size.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation gd:=ArithmeticGuardedStampProgram.guarded.
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition parts (p:fs) d n A B l g a b x y c h j:=And (Eq l (binder_stamp g c a b)) (And (row p d n A a x h) (And (row p d (Succ n) B b y j) (And (sel (p 9) (guard p) (Succ n) Zero B b c) (And (Le (Succ c) g) (Le y g))))).
Lemma parts_ren p d n A B l g a b x y c h j f:rename_formula f (parts p d n A B l g a b x y c h j)=parts (ren f p) (rn f d) (rn f n) (rn f A) (rn f B) (rn f l) (rn f g) (rn f a) (rn f b) (rn f x) (rn f y) (rn f c) (rn f h) (rn f j).
Proof. unfold parts,binder_stamp;cbn [rename_formula];rewrite !ArithmeticCallSyntax.pair_rename,!ArithmeticUniformStampObservers.row_ren,ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren;reflexivity. Qed.
Definition move G p d d' n n' t t' l g h (D:derives G (Eq d d')) (N:derives G (Eq n n')) (T:derives G (Eq t t')) (L:derives G (row p d n t l g h)):derives G (row p d' n' t' l g h).
Proof. apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact L]|apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact L]|eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact L]]];repeat split;first [exact D|exact N|exact T|apply eq_reflexivity|exact tt]. Defined.
Theorem observe G p d n A B l g old X (M:derives G (models p)) (O:derives G (row p d n (binary TLam A B) l g old))
 (go:forall K f a b x y c h j,ext G K f->derives K (parts (ren f p) (rn f d) (rn f n) (rn f A) (rn f B) (rn f l) (rn f g) a b x y c h j)->derives K (rename_formula f X)):derives G X.
Proof.
 assert (mm:derives G (model_at (pars p))) by get M.
 eapply (invert G (pars p) d n (binary TLam A B) l g old X mm (and_left _ _ _ O));intros K f mv k s V ed en et el eg eh tests data.
 rewrite binary_rename in et;destruct k as [[]|[]|[]];try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 apply (go K f (s 4) (s 5) (s 6) (s 7) (s 10) (s 8) (s 9) mv).
 pose proof (mv _ M) as m;rewrite ArithmeticUniformStampObservers.models_ren in m;pose proof (mv _ O) as o;rewrite ArithmeticUniformStampObservers.row_ren,binary_rename in o.
 pose (q:=ren f p);pose (k:=Binder true).
 assert (ce:derives K (act (q 5) (ceil q) (q 0) (source k s) (stamp k s))) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact o];split;[apply eq_reflexivity|split;[apply symmetry;exact et|split;[apply symmetry;exact el|exact tt]]]).
 assert (gu:derives K (gd (q 10) (guard q) (s 1) (source k s) (stamp k s))) by (eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact o];repeat split;first [apply symmetry;assumption|exact tt]).
 pose proof (ArithmeticRankedLabelViews.view K (ceil q) (q 5) (q 0) k s ltac:(get m) ce) as sizes.
 pose proof (ArithmeticGuardedStampViews.binder K (guard q) (q 9) (q 10) (s 1) (s 2) (s 3) (s 4) (s 5) (s 11) (s 10) true ltac:(get m) gu) as lexical.
 pose proof (binary_first _ _ _ _ _ _ et) as ea;pose proof (binary_second _ _ _ _ _ _ et) as eb;destruct data as [L R].
 apply and_intro.
 - eapply transitivity;[apply symmetry;exact el|apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[exact eg|apply eq_reflexivity]|apply eq_reflexivity]].
 - apply and_intro.
   + eapply (move K q _ _ _ _ _ _ _ _ _ ed en ea);apply and_intro;[exact L|apply and_intro;[get sizes|get lexical]].
   + apply and_intro.
     * eapply (move K q _ _ _ _ _ _ _ _ _ ed (successor _ _ _ en) eb);apply and_intro;[exact R|apply and_intro;[get sizes|get lexical]].
     * apply and_intro;[eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact lexical];repeat split;first [apply successor;exact en|exact eb|apply eq_reflexivity|exact tt]|apply and_intro;eapply right_equality;[exact eg|get tests|exact eg|get tests]].
Qed.
End ArithmeticUniformLambdaView.
Print Assumptions ArithmeticUniformLambdaView.observe.
