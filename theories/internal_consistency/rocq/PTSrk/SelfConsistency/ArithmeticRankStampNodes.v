(** Assemble grade witnesses at the literal constructors, including the
    head bit needed by neutral application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAuxiliaryTypingConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticRankStampConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampBudget ArithmeticRankStampWitness
 ArithmeticRawExponentBudget ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticNumericEnvelopes ArithmeticNormalConstructors ArithmeticNormalViews
 ArithmeticNormalAtomicView ArithmeticNormalInversion ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticCallBounds.
Module ArithmeticRankStampNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankStampWitness.ArithmeticRankStampWitness.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation leaf_tag:=ArithmeticNormalConstructors.leaf_tag.
Definition params P Z (i:nat):=match i with 0=>carrier P|1=>Z|2=>syntax_table P|_=>Succ (syntax_bound P) end.
Definition visible G P n D t T i (H:derives G (typing P n D t T)):derives G (Le (nth i [n;D;t;T] Zero) (normal_bound P)).
Proof. exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing _ i H). Defined.
Definition width_le G P x (H:derives G (Le x (normal_bound P))):derives G (Le x (width P)).
Proof. eapply transitive;[exact H|apply normal_width]. Defined.
Definition capacity G P x (H:derives G (Le x (width P))):derives G (Le x (carrier P)).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[apply (ArithmeticCallEnvelope.level_increases 7)|exact (ArithmeticRankStampBudget.field G (width P) (normal_bound P) x H)].
Defined.
Definition used G P Z n t l g h i (H:derives G (entry P Z n t l g h)):derives G (Le (nth i [Zero;n;t;l;g;h] Zero) (carrier P)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G Z (Succ (carrier P)) Context _ i H). Defined.
Definition locals n x y l r i j h h' a g (z:nat):=match z with 0=>Zero|1=>n|2=>x|3=>y|4=>l|5=>r|6=>i|7=>j|8=>h|9=>h'|10=>a|_=>g end.
Definition leaf_at G v P Z n D x T g (M:derives G (conditions P)) (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (unary (leaf_tag v) x) T)) (N:derives G (normal P n (unary (leaf_tag v) x)))
 (BG:derives G (Le g (width P))):derives G (payload P Z n (unary (leaf_tag v) x) (stamp_leaf v g) (stamp_leaf v g) Zero).
Proof.
 set (u:=unary (leaf_tag v) x);set (j:=stamp_leaf v g).
 assert (B:derives G (Le j (width P))) by (unfold j,stamp_leaf;destruct v;[exact BG|apply zero]).
 assert (BT:derives G (Le u (normal_bound P))) by (exact (visible _ _ _ _ _ _ 2 TY)).
 assert (BN:derives G (Le n (width P))) by (apply width_le;exact (visible _ _ _ _ _ _ 0 TY)).
 pose proof (ArithmeticRankStampBudget.field G (width P) u j B) as fit.
 apply and_intro;[exact fit|apply and_intro;[|apply imp_intro,eq_reflexivity]].
 set (s:=fun i:nat=>match i with 0=>Zero|1=>n|2=>x|_=>g end).
 eapply (ArithmeticRankStampConstructors.install G (Leaf v) (params P Z) s);[exact Z0| | |apply eq_reflexivity|].
 - intros i H;destruct i as [|[|[|[|i]]]];try (destruct v;cbn in H;lia);apply capacity;first [apply zero|exact BN|exact BG|idtac].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|apply width_le;exact BT].
 - eapply ArithmeticRankStampBudget.query_bound;[apply zero|exact BN|apply width_le;exact BT|exact BT|exact fit|exact B|apply zero].
 - eapply (ArithmeticNormalViews.leaf_scope G v);[exact (normal_model G P M)|].
   eapply ArithmeticNormalAtomicView.normal_atomic;[destruct v;discriminate|exact (normal_model G P M)|exact N].
Qed.
Definition leaf G v P Z n D x T g (M:derives G (conditions P)) (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (unary (leaf_tag v) x) T)) (N:derives G (normal P n (unary (leaf_tag v) x)))
 (BG:derives G (Le g (width P))):derives G (output P Z n (unary (leaf_tag v) x) (stamp_leaf v g)).
Proof. eapply close;eapply leaf_at;eassumption. Qed.
Definition binder_at G (lam:bool) P Z n D x y T g a l r i j h h' (M:derives G (conditions P)) (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (binary (if lam then TLam else TPi) x y) T))
 (BA:derives G (Le a (width P))) (BG:derives G (Le g (width P)))
 (L:derives G (payload P Z n x i l h)) (R:derives G (payload P Z (Succ n) y j r h'))
 (BD:derives G (if lam then And (Le (Succ a) g) (Le j g) else Eq Zero Zero)):
 derives G (payload P Z n (binary (if lam then TLam else TPi) x y) (if lam then g else Zero) (binder_stamp (if lam then g else Zero) a l r) (if lam then Succ Zero else Zero)).
Proof.
 set (u:=binary (if lam then TLam else TPi) x y);set (v:=if lam then g else Zero).
 assert (BV:derives G (Le v (width P))) by (unfold v;destruct lam;[exact BG|apply zero]).
 assert (BT:derives G (Le u (normal_bound P))) by (exact (visible _ _ _ _ _ _ 2 TY)).
 assert (BN:derives G (Le n (width P))) by (apply width_le;exact (visible _ _ _ _ _ _ 0 TY)).
 pose proof (ArithmeticRankStampBudget.binder G (width P) (if lam then TLam else TPi) x y v a l r BV BA (and_left _ _ _ L) (and_left _ _ _ R)) as fit.
 pose proof (and_left _ _ _ (and_right _ _ _ L)) as EL;pose proof (and_left _ _ _ (and_right _ _ _ R)) as ER.
 apply and_intro;[exact fit|apply and_intro].
 - pose (s:=locals n x y l r i j h h' a g).
   destruct lam;[eapply (ArithmeticRankStampConstructors.install G (Binder true) (params P Z) s)|eapply (ArithmeticRankStampConstructors.install G (Binder false) (params P Z) s)];
   [exact Z0| | |apply and_intro;[apply (and_left _ _ _ BD)|apply and_intro;[apply (and_right _ _ _ BD)|apply eq_reflexivity]]|split;[exact EL|exact ER]|
    exact Z0| | |apply eq_reflexivity|split;[exact EL|exact ER]].
   all: first [eapply ArithmeticRankStampBudget.query_bound;[apply zero|exact BN|apply width_le;exact BT|exact BT|exact fit|exact BV|first [apply one_width|apply zero]]|idtac].
   all: intros z H;do 12 (destruct z as [|z];[cbn [s locals params];first [apply capacity;first [apply zero|exact BN|exact BA|exact BG]|
    exact (used _ _ _ _ _ _ _ _ 2 EL)|exact (used _ _ _ _ _ _ _ _ 2 ER)|exact (used _ _ _ _ _ _ _ _ 3 EL)|exact (used _ _ _ _ _ _ _ _ 3 ER)|
    exact (used _ _ _ _ _ _ _ _ 4 EL)|exact (used _ _ _ _ _ _ _ _ 4 ER)|exact (used _ _ _ _ _ _ _ _ 5 EL)|exact (used _ _ _ _ _ _ _ _ 5 ER)]|]);cbn in H;lia.
 - apply imp_intro;destruct lam;[apply false_elim;eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact (normal_model G P M)|apply here]|apply eq_reflexivity].
Qed.
Definition binder G (lam:bool) P Z n D x y T g a l r i j h h' (M:derives G (conditions P)) (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (binary (if lam then TLam else TPi) x y) T))
 (BA:derives G (Le a (width P))) (BG:derives G (Le g (width P)))
 (L:derives G (payload P Z n x i l h)) (R:derives G (payload P Z (Succ n) y j r h'))
 (BD:derives G (if lam then And (Le (Succ a) g) (Le j g) else Eq Zero Zero)):
 derives G (output P Z n (binary (if lam then TLam else TPi) x y) (if lam then g else Zero)).
Proof. eapply close;exact (binder_at G lam P Z n D x y T g a l r i j h h' M Z0 TY BA BG L R BD). Qed.
End ArithmeticRankStampNodes.
Print Assumptions ArithmeticRankStampNodes.leaf.
Print Assumptions ArithmeticRankStampNodes.binder.
