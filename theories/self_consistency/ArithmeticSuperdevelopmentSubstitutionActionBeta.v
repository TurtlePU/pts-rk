(** The hidden lambda and argument of a computed-head contraction have
    scopes and code bounds obtained from the two actual child edges.
    Substitution constructs their images inside the fixed raw checker;
    interchange installs the new beta equation in the target graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticScopeViews ArithmeticModelCarrier ArithmeticWorkerBodyRankOneResult ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionBeta ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionActionNodes ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionActionBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels.ArithmeticSuperdevelopmentSubstitutionActionModels.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation arg:=ArithmeticSuperdevelopmentSubstitutionArgument.entry.
Local Abbreviation fuel:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.fuel.
Definition original (p:nat->term) v b s:=fact (p 2) (p 3) Substitute [Zero;v;b;s].
Lemma original_rename p v b s f:rename_formula f (original p v b s)=original (ren f p) (rename_term f v) (rename_term f b) (rename_term f s).
Proof. apply fact_rename. Qed.
Record data G p m n k x y f u a b v s l r:Type:=Data {
 frame:settings G p;premise:derives G (inputs p m (App f u) s n k x y l r);
 head:derives G (observed p m f (Lam a b));operand:derives G (observed p m u v);contraction:derives G (original p v b s);
 left:derives G (row p m f (Lam a b));right:derives G (row p m u v)}.
Arguments frame {G p m n k x y f u a b v s l r} _.
Arguments premise {G p m n k x y f u a b v s l r} _.
Arguments head {G p m n k x y f u a b v s l r} _.
Arguments operand {G p m n k x y f u a b v s l r} _.
Lemma observed_rename p m t u f:rename_formula f (observed p m t u)=observed (ren f p) (rename_term f m) (rename_term f t) (rename_term f u).
Proof. apply ArithmeticWorkerBodyParallelProgram.pass_rename. Qed.
Local Ltac send z H:=first [let E:=fresh in pose proof (z _ H) as E;rewrite observed_rename in E;rewrite ?binary_rename in E;exact E|ArithmeticSuperdevelopmentSubstitutionActionNodes.send z H].
Local Ltac split_input H J I B S X Y E L R:=ArithmeticSuperdevelopmentSubstitutionActionNodes.split_input H J I B S X Y E L R.
Definition lift G p m n k x y f u a b v s l r K g (z:move G K g) (P:data G p m n k x y f u a b v s l r):
 data K (ren g p) (rename_term g m) (rename_term g n) (rename_term g k) (rename_term g x) (rename_term g y) (rename_term g f) (rename_term g u) (rename_term g a) (rename_term g b) (rename_term g v) (rename_term g s) (rename_term g l) (rename_term g r).
Proof. destruct P as [F H A V C L R];constructor;[exact (ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p K g z (ren g p) (fun _=>eq_refl) F)|send z H|send z A|send z V|pose proof (z _ C) as E;rewrite original_rename in E;exact E|send z L|send z R]. Defined.
Definition scope_at G p m n t (E:derives G (Eq m n)) (H:derives G (sc p m t)):derives G (sc p n t).
Proof. eapply ArithmeticFactTransport.transport;[|exact H];split;[exact E|split;[apply eq_reflexivity|exact tt]]. Defined.
Definition base G p t (H:derives G (Le t (p 0))):derives G (Le t (local_limit p)).
Proof. eapply transitive;[exact H|eapply transitive;[apply successor_right,successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right]]. Defined.
Definition depth G p m n t u (J:derives G (Eq m (Succ n))) (O:derives G (observed p m t u)):derives G (Le (Succ (Succ n)) (local_limit p)).
Proof.
 eapply left_equality;[apply successor;exact J|].
 eapply transitive;[apply successor_monotone;exact (ArithmeticSuperdevelopmentSubstitutionScope.field G p m t u 0 O)|eapply transitive;[apply successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition subst_scope G p n y (F:settings G p) (N:derives G (Le n (p 13))) (Y:derives G (arg p n y)):derives G (fact (p 19) (Succ (p 18)) Scope [n;y]).
Proof.
 apply compact;[exact F| | |exact (and_left _ _ _ Y)].
 - eapply transitive;[exact N|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
 - eapply transitive;[exact (ArithmeticSuperdevelopmentSubstitutionArgument.price G p n y (ArithmeticSuperdevelopmentSubstitutionArgumentAction.profile (arguments F)) Y N)|eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]].
Defined.
Definition pre_scope G p m n k x y f u a b v s l r (P:data G p m n k x y f u a b v s l r):
 derives G (And (sc p (Succ n) (Lam a b)) (sc p (Succ n) v)).
Proof.
 pose proof (premise P) as H;split_input H hJ hI hB hS hX hY hE hL hR.
 pose proof (ArithmeticScopeViews.node_children G AppNode (p 4) (p 5) m f u (scope_model G p (frame P)) hS) as src.
 apply and_intro;eapply scope_at;[exact hJ|eapply post;[exact (frame P)|exact (head P)|exact (and_left _ _ _ src)]|exact hJ|eapply post;[exact (frame P)|exact (operand P)|exact (and_right _ _ _ src)]].
Defined.
Definition fresh G p m n k y t u Z (F:settings G p) (J:derives G (Eq m (Succ n))) (I:derives G (Le k n)) (N:derives G (Le n (p 13))) (Y:derives G (arg p n y))
 (O:derives G (observed p m t u)) (S0:derives G (sc p (Succ n) u))
 (go:forall K g,move G K g->forall h,derives K (raw (ren g p) (rename_term g k) (rename_term g y) (rename_term g u) h)->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply choose;[exact F|exact (subst_scope G p n y F N Y)| |exact I|exact go].
 eapply compact;[exact F|apply ArithmeticCallBounds.forget_successor;exact (depth G p m n t u J O)|exact (base G p u (ArithmeticSuperdevelopmentSubstitutionScope.field G p m t u 2 O))|exact S0].
Defined.
Definition assemble G p m n k x y f u a b v s l r X Y w ht im (P:data G p m n k x y f u a b v s l r)
 (V:derives G (ArithmeticSubstitutionNodeView.point AppNode (p 7) (Succ (p 6)) k x f u l X Y w))
 (H:derives G (raw p k y (Lam a b) ht)) (A:derives G (raw p k y v im)):derives G (target p n l r).
Proof.
 pose proof (pre_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P) as scopes.
 destruct P as [F T E U C L R];split_input T hJ hI hB hS hX hY hE hL hR.
 pose proof (ArithmeticScopeViews.node_children G AppNode (p 4) (p 5) m f u (scope_model G p F) hS) as src.
 pose proof (ArithmeticScopeViews.node_children G LamNode (p 4) (p 5) (Succ n) a b (scope_model G p F) (and_left _ _ _ scopes)) as body.
 assert (N:derives G (Le n (p 13))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact hB]).
 pose proof (depth G p m n f (Lam a b) hJ E) as n2.
 pose proof (ArithmeticSuperdevelopmentSubstitutionScope.field G p m f (Lam a b) 2 E) as lam_bound.
 pose proof (ArithmeticSuperdevelopmentSubstitutionScope.field G p m u v 2 U) as arg_bound.
 assert (left_child:derives G (target p n X ht)).
 { eapply (use G p m f (Lam a b) n k x y X ht (seed_room F) L).
   repeat first [exact hJ|exact hI|exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.left_price G p AppNode n f u hB)|exact (and_left _ _ _ src)|exact hX|exact hY|exact hE|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ V)))|exact H|apply and_intro]. }
 assert (right_child:derives G (target p n Y im)).
 { eapply (use G p m u v n k x y Y im (seed_room F) R).
   repeat first [exact hJ|exact hI|exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.right_price G p AppNode n f u hB)|exact (and_right _ _ _ src)|exact hX|exact hY|exact hE|exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.replace_argument G p k w x u Y (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ V))) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ V))))|exact A|apply and_intro]. }
 eapply ArithmeticSuperdevelopmentSubstitutionActionNodes.replace_target;[apply symmetry;exact (and_left _ _ _ V)|apply eq_reflexivity|].
 eapply (ArithmeticSuperdevelopmentSubstitutionBeta.beta G (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) n k v y s a b r ht im X Y).
 constructor;[exact (raw_model G p F)|exact (target_raw G p F)|exact (interchange G p F)|exact (target_graph F)|exact hI| | | | |exact hR|exact H|exact A|exact left_child|exact right_child|].
 - eapply raw_scope;[exact F|exact n2|eapply base;eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact lam_bound]|exact (and_right _ _ _ body)].
 - eapply raw_scope;[exact F|apply ArithmeticCallBounds.forget_successor;exact n2|exact (base G p v arg_bound)|exact (and_right _ _ _ scopes)].
 - eapply ArithmeticModelCarrier.original_fact;[exact (small_to_raw G p F)|exact (small G p F)|exact (raw_model G p F)|exact (subst_scope G p n y F N hY)].
 - pose proof (external_model G p F) as M;unfold original in C;rewrite (width G p F) in M,C.
   eapply ArithmeticModelCarrier.original_fact;[exact (external_to_raw G p F)|exact M|exact (raw_model G p F)|exact C].
 - apply head_room;[exact F|eapply transitive;[exact N|exact (seed_room F)]|eapply left_equality;[exact (and_left _ _ _ V)|exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.output_bound G p k x _ l hL)]|exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.output_bound G p k y s r hR)].
Defined.
Definition argument G p m n k x y f u a b v s l r X Y w ht (P:data G p m n k x y f u a b v s l r)
 (V:derives G (ArithmeticSubstitutionNodeView.point AppNode (p 7) (Succ (p 6)) k x f u l X Y w))
 (H:derives G (raw p k y (Lam a b) ht)):derives G (target p n l r).
Proof.
 pose proof (premise P) as T;split_input T hJ hI hB hS hX hY hE hL hR.
 eapply (fresh G p m n k y u v);[exact (frame P)|exact hJ|exact hI|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact hB]|exact hY|exact (operand P)|exact (and_right _ _ _ (pre_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P))|].
 intros K g z im I0;rewrite ArithmeticSuperdevelopmentSubstitutionActionNodes.target_rename.
 eapply assemble;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K g z P)|send z V|send z H|exact I0].
Defined.
Definition function G p m n k x y f u a b v s l r X Y w (P:data G p m n k x y f u a b v s l r)
 (V:derives G (ArithmeticSubstitutionNodeView.point AppNode (p 7) (Succ (p 6)) k x f u l X Y w)):derives G (target p n l r).
Proof.
 pose proof (premise P) as T;split_input T hJ hI hB hS hX hY hE hL hR.
 eapply (fresh G p m n k y f (Lam a b));[exact (frame P)|exact hJ|exact hI|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact hB]|exact hY|exact (head P)|exact (and_left _ _ _ (pre_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P))|].
 intros K g z ht H;rewrite ArithmeticSuperdevelopmentSubstitutionActionNodes.target_rename;rewrite binary_rename in H.
 eapply argument;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K g z P)|send z V|exact H].
Defined.
Theorem complete G p m f u a b v s (F:settings G p) (O:derives G (observed p m f (Lam a b))) (D:derives G (observed p m u v))
 (B:derives G (original p v b s)) (L:derives G (row p m f (Lam a b))) (R:derives G (row p m u v)):derives G (row p m (App f u) s).
Proof.
 apply build;intros K g z n k x y l r T;rewrite binary_rename in T.
 pose (q:=ren g p);pose proof (ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p K g z q (fun _=>eq_refl) F) as ff.
 assert (P:data K q (rename_term g m) n k x y (rename_term g f) (rename_term g u) (rename_term g a) (rename_term g b) (rename_term g v) (rename_term g s) l r).
 { constructor;[exact ff|exact T|send z O|send z D|pose proof (z _ B) as e;rewrite original_rename in e;exact e|send z L|send z R]. }
 split_input T hJ hI hB hS hX hY hE hL hR.
 eapply (ArithmeticSuperdevelopmentSubstitutionBeta.open_node K AppNode (q 6) (q 7) k x (rename_term g f) (rename_term g u) l);[exact (raw_model K q ff)|exact hL|].
 intros K' g' z' a1 a2 w H;rewrite ArithmeticSuperdevelopmentSubstitutionActionNodes.target_rename.
 eapply function;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K' g' z' P)|exact H].
Qed.
End ArithmeticSuperdevelopmentSubstitutionActionBeta.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionActionBeta.complete.
