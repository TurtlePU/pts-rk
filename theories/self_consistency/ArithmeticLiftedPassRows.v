(** Leaves, binders and every rigid application assemble the actual lifted
    edges of their two children, retaining exactly the old grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticWorkerBodyParallelProgram ArithmeticNormalConstructors ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage.
Module ArithmeticLiftedPassRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors.
Local Abbreviation fs:=(nat->term).
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation bt:=ArithmeticWorkerBodyParallelProgram.binder_tag.
Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Definition edge (p:fs):=seen (box p).
Definition rank_room G p:derives G (Le (rank p) (box p 0)).
Proof. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];exact (ArithmeticCallBounds.call_field G Shift [rank p;rank p;rank p;rank p;rank p] 0). Defined.
Definition field G p n t l u a i (E:derives G (edge p n t l u a)):derives G (Le (nth i [n;t;l;u;a] Zero) (box p 0)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G (box p 1) (Succ(box p 0)) Shift [n;t;l;u;a] i E). Defined.
Definition rf G p d n t l g h i (E:derives G (row p d n t l g h)):derives G (Le (nth i [d;n;t;l;g;h] Zero) (box p 0)).
Proof. eapply transitive;[exact (ArithmeticRankedCompactRows.field G (pars p) d n t l g h i (and_left _ _ _ E))|apply rank_room]. Defined.
Definition headroom G p d n t l g h c u a j (L:derives G (row p d n t l g h)) (R:derives G (row p c n u a g j)):derives G (Le (query n t l u a) (box p 0)).
Proof. exact (ArithmeticLiftedPassStorage.edge_bound G p d n t l g h c u a j (p 11) L R). Defined.
Definition leaf G p var d n x l g h (M:derives G (tables (box p))) (V:derives G (row p d n (unary (ArithmeticNormalConstructors.leaf_tag var) x) l g h)):
 derives G (edge p n (unary (ArithmeticNormalConstructors.leaf_tag var) x) l (unary (ArithmeticNormalConstructors.leaf_tag var) x) l).
Proof.
 pose (s:=fun i=>nth i [n;x;Zero;l] Zero);eapply (install G (box p) (Leaf var) s M).
 - intros [|[|[|[|i]]]] B;try (destruct var;cbn in B;lia);first [exact (rf _ _ _ _ _ _ _ _ 1 V)|exact (rf _ _ _ _ _ _ _ _ 3 V)|apply zero|eapply transitive;[apply ArithmeticRankedCompactRows.right_small|exact (rf _ _ _ _ _ _ _ _ 2 V)]].
 - exact (headroom _ _ _ _ _ _ _ _ _ _ _ _ V V).
 - apply eq_reflexivity.
 - apply eq_reflexivity.
Qed.
Definition grid (n t u l r g c x y a b z:term) i:=nth i [n;t;u;l;r;g;c;x;y;a;b;z] Zero.
Definition grid_room G W n t u l r g c x y a b z
 (b0:derives G (Le n W)) (b1:derives G (Le t W)) (b2:derives G (Le u W)) (b3:derives G (Le l W)) (b4:derives G (Le r W)) (b5:derives G (Le g W)) (b6:derives G (Le c W)) (b7:derives G (Le x W)) (b8:derives G (Le y W)) (b9:derives G (Le a W)) (b10:derives G (Le b W)) (b11:derives G (Le z W)):forall i,derives G (Le (grid n t u l r g c x y a b z i) W).
Proof. intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]];first [assumption|destruct i;apply zero]. Defined.
Theorem binder G p v d n t u l r g c h e x y a b j (M:derives G (tables (box p))) (L:derives G (edge p n t l x a)) (R:derives G (edge p (Succ n) u r y b))
 (P:derives G (row p d n (binary (bt v) t u) (bind g c l r) g h)) (N:derives G (row p e n (binary (bt v) x y) (bind g c a b) g j)):
 derives G (edge p n (binary (bt v) t u) (bind g c l r) (binary (bt v) x y) (bind g c a b)).
Proof.
 pose (s:=grid n t u l r g c x y a b Zero);eapply (install G (box p) (Binder v) s M).
 - intros i _;eapply grid_room;[exact (field _ _ _ _ _ _ _ 0 L)|exact (field _ _ _ _ _ _ _ 1 L)|exact (field _ _ _ _ _ _ _ 1 R)|exact (field _ _ _ _ _ _ _ 2 L)|exact (field _ _ _ _ _ _ _ 2 R)|exact (rf _ _ _ _ _ _ _ _ 4 P)| |exact (field _ _ _ _ _ _ _ 3 L)|exact (field _ _ _ _ _ _ _ 3 R)|exact (field _ _ _ _ _ _ _ 4 L)|exact (field _ _ _ _ _ _ _ 4 R)|apply zero].
   eapply transitive;[apply ArithmeticRankedCompactRows.right_small|eapply transitive;[apply ArithmeticRankedCompactRows.left_small|exact (rf _ _ _ _ _ _ _ _ 3 P)]].
 - exact (headroom _ _ _ _ _ _ _ _ _ _ _ _ P N).
 - apply and_intro;assumption.
 - apply eq_reflexivity.
Qed.
Theorem keep G p v d n t u l r g h e x z y a b j (M:derives G (tables (box p))) (L:derives G (edge p n t l (rigid v x z) a)) (R:derives G (edge p n u r y b))
 (P:derives G (row p d n (binary TApp t u) (app g l r) g h)) (N:derives G (row p e n (binary TApp (rigid v x z) y) (app g a b) g j)):
 derives G (edge p n (binary TApp t u) (app g l r) (binary TApp (rigid v x z) y) (app g a b)).
Proof.
 pose (w:=match v with ArithmeticWorkerBodyParallelProgram.SortHead|ArithmeticWorkerBodyParallelProgram.VariableHead=>Zero|_=>z end).
 pose (s:=grid n t u l r g Zero x y a b w).
 assert (parts:derives G (And (Le x (box p 0)) (Le w (box p 0)))).
 { pose proof (field _ _ _ _ _ _ _ 3 L) as B;destruct v;apply and_intro;
   first [apply zero|eapply transitive;[|exact B];first [apply ArithmeticRankedCompactRows.right_small|apply ArithmeticCallBounds.forget_successor,first_bound|apply ArithmeticCallBounds.forget_successor,second_bound]]. }
 assert (F:forall i,derives G (Le (s i) (box p 0))).
 { intros i;eapply grid_room;[exact (field _ _ _ _ _ _ _ 0 L)|exact (field _ _ _ _ _ _ _ 1 L)|exact (field _ _ _ _ _ _ _ 1 R)|exact (field _ _ _ _ _ _ _ 2 L)|exact (field _ _ _ _ _ _ _ 2 R)|exact (rf _ _ _ _ _ _ _ _ 4 P)|apply zero|eapply and_left;exact parts|exact (field _ _ _ _ _ _ _ 3 R)|exact (field _ _ _ _ _ _ _ 4 L)|exact (field _ _ _ _ _ _ _ 4 R)|eapply and_right;exact parts]. }
 destruct v;match goal with L:derives _ (edge _ _ _ _ (rigid ?q _ _) _) |- _=>eapply (install G (box p) (Keep q) s M) end;first [intros i _;apply F|exact (headroom _ _ _ _ _ _ _ _ _ _ _ _ P N)|apply and_intro;assumption|apply eq_reflexivity].
Qed.
End ArithmeticLiftedPassRows.
Print Assumptions ArithmeticLiftedPassRows.binder.
Print Assumptions ArithmeticLiftedPassRows.keep.
