(** Two passes have the same result at a binary constructor after comparison
    of the observations at its two strict subterms. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassEffect ArithmeticParallelPassUniquenessSyntax.
Module ArithmeticParallelPassNodeAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax.ArithmeticParallelPassUniquenessSyntax.
Definition from_details G p q k n t a b v w x y X Y
 (M:derives G (frame p)) (N:derives G (frame q)) (I:derives G (before (property p q) t))
 (S0:derives G (Eq t (binary (tag k) a b)))
 (L:derives G (details p k n a b v x y)) (R:derives G (details q k n a b w X Y)):derives G (Eq v w).
Proof.
 pose proof (prior G p q t a I (right_equality _ _ _ _ (symmetry _ _ _ S0) (first_bound _ (tag k) a b))) as ia.
 pose proof (prior G p q t b I (right_equality _ _ _ _ (symmetry _ _ _ S0) (second_bound _ (tag k) a b))) as ib.
 pose proof (use_at G p q a n x X ia (and_left _ _ _ L) (and_left _ _ _ R)) as ex.
 pose proof (use_at G p q b (next k n) y Y ib (and_left _ _ _ (and_right _ _ _ L)) (and_left _ _ _ (and_right _ _ _ R))) as ey.
 pose proof (and_right _ _ _ (and_right _ _ _ L)) as lv;pose proof (and_right _ _ _ (and_right _ _ _ R)) as rv.
 destruct k;[| |eapply ArithmeticParallelPassEffect.agree;[exact M|exact N|eapply ArithmeticParallelPassEffect.transport;[exact ex|exact ey|exact lv]|exact rv]].
 all: eapply transitivity;[exact lv|eapply transitivity;[apply binary_equal;[exact ex|exact ey]|apply symmetry;exact rv]].
Defined.
Definition open_view G p k n a b v Z (H:derives G (view p k n a b v))
 (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall x y,
 derives K (details (ren f p) k (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f v) x y)->
 derives K (rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;
 eapply (go _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 (radius p) G _) (Var 1) (Var 0));apply here. Defined.
Ltac move_data m H :=
 let U:=fresh in pose proof (m _ H) as U;
 first [rewrite frame_rename in U|rewrite before_rename,property_rename in U|rewrite details_rename in U|rewrite view_rename in U|cbn [rename_formula] in U;rewrite ArithmeticBinaryConstructors.binary_rename in U];exact U.
Definition right_view G p q k n t a b v w x y
 (M:derives G (frame p)) (N:derives G (frame q)) (I:derives G (before (property p q) t))
 (E:derives G (Eq t (binary (tag k) a b))) (L:derives G (details p k n a b v x y))
 (R:derives G (view q k n a b w)):derives G (Eq v w).
Proof.
 eapply open_view;[exact R|];intros K f m X Y D.
 cbn [rename_formula];eapply (from_details K (ren f p) (ren f q) k (rename_term f n) (rename_term f t));
 [move_data m M|move_data m N|move_data m I|move_data m E|move_data m L|exact D].
Defined.
Definition views G p q k n t a b v w
 (M:derives G (frame p)) (N:derives G (frame q)) (I:derives G (before (property p q) t))
 (E:derives G (Eq t (binary (tag k) a b))) (L:derives G (view p k n a b v))
 (R:derives G (view q k n a b w)):derives G (Eq v w).
Proof.
 eapply open_view;[exact L|];intros K f m x y D.
 cbn [rename_formula];eapply (right_view K (ren f p) (ren f q) k (rename_term f n) (rename_term f t));
 [move_data m M|move_data m N|move_data m I|move_data m E|exact D|move_data m R].
Defined.
Definition input G p n t s v (E:derives G (Eq t s)) (H:derives G (obs p n t v)):derives G (obs p n s v).
Proof.
 pose proof (eq_subst G t s (obs (ren S p) (shift_term n) (Var 0) (shift_term v))) as e.
 unfold inst in e;rewrite !obs_subst in e;cbn [subst_term replace_zero] in e;rewrite !instantiate_shift_term in e.
 rewrite (obs_ext _ p _ _ _ (fun i=>instantiate_shift_term t (p i))),
         (obs_ext _ p _ _ _ (fun i=>instantiate_shift_term s (p i))) in e;exact (e E H).
Defined.
Definition node G p q k n t a b v w
 (M:derives G (frame p)) (N:derives G (frame q)) (I:derives G (before (property p q) t))
 (E:derives G (Eq t (binary (tag k) a b))) (L:derives G (obs p n t v))
 (R:derives G (obs q n t w)):derives G (Eq v w).
Proof. eapply (views G p q k n t a b);[exact M|exact N|exact I|exact E|
 apply ArithmeticParallelPassNodeView.node;[exact M|eapply input;[exact E|exact L]]|
 apply ArithmeticParallelPassNodeView.node;[exact N|eapply input;[exact E|exact R]]]. Defined.
End ArithmeticParallelPassNodeAgreement.
