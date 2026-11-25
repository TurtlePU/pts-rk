(** Both raw outputs of a structural rule are inverted. At a binder the
    two genuine shifts move the varying substitution edge together with its
    original uniform profiles; an application keeps its substituents. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticScopeViews ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionBeta ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionActionNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels.ArithmeticSuperdevelopmentSubstitutionActionModels.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation arg:=ArithmeticSuperdevelopmentSubstitutionArgument.entry.
Local Abbreviation edge:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge.
Local Abbreviation point:=ArithmeticSubstitutionNodeView.point.
Local Abbreviation link:=ArithmeticSubstitutionBinaryConstructors.link.
Lemma target_rename p n t u f:rename_formula f (target p n t u)=target (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. apply ArithmeticWorkerBodyParallelProgram.pass_rename. Qed.
Lemma row_rename p n t u f:rename_formula f (row p n t u)=row (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. apply (test_rename claim). Qed.
Lemma raw_rename p k x t u f:rename_formula f (raw p k x t u)=raw (ren f p) (rename_term f k) (rename_term f x) (rename_term f t) (rename_term f u).
Proof. apply fact_rename. Qed.
Definition replace_argument G p k x y t u (e:derives G (Eq x y)) (H:derives G (raw p k x t u)):derives G (raw p k y t u).
Proof. eapply ArithmeticFactTransport.transport;[|exact H];split;[apply eq_reflexivity|split;[exact e|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. Defined.
Definition replace_target G p n t t' u u' (T:derives G (Eq t t')) (U:derives G (Eq u u')) (A:derives G (target p n t u)):derives G (target p n t' u').
Proof. eapply ArithmeticFactTransport.transport;[|exact A];split;[apply eq_reflexivity|split;[exact T|split;[exact U|exact tt]]]. Defined.
Definition output_bound G p k x t a (S:derives G (raw p k x t a)):derives G (Le a (p 6)).
Proof. apply reflects;exact (field_bound G (p 7) (Succ (p 6)) Substitute [k;x;t;a] 3 S). Defined.
Definition left_price G p mode n a b (H:derives G (Le (Add n (binary (tag mode) a b)) (p 13))):derives G (Le (Add n a) (p 13)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,first_bound|exact H]. Defined.
Definition right_price G p mode n a b (H:derives G (Le (Add n (binary (tag mode) a b)) (p 13))):derives G (Le (Add (next mode n) b) (p 13)).
Proof.
 assert (B:derives G (Le (Add n (Succ b)) (p 13))) by (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,second_bound|exact H]).
 destruct mode;cbn [next];[| |eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;apply successor_right,reflexive|exact B]].
 all: eapply left_equality;[apply symmetry,left_successor|];eapply left_equality;[apply arithmetic,addition_successor|exact B].
Defined.
Definition right_child G (p:nat->term) mode m n k x y v w b d Y V (F:settings G p)
 (J:derives G (Eq m (Succ n))) (I:derives G (Le k n)) (N:derives G (Le n (p 13)))
 (S:derives G (sc p (next mode m) b)) (B:derives G (Le (Add (next mode n) b) (p 13)))
 (X:derives G (arg p n x)) (Z:derives G (arg p n y)) (E:derives G (edge p n x y))
 (A:derives G (link mode (p 7) (Succ(p 6)) x v)) (C:derives G (link mode (p 7) (Succ(p 6)) y w))
 (L:derives G (raw p (next mode k) v b Y)) (R:derives G (raw p (next mode k) w d V)) (H:derives G (row p (next mode m) b d)):derives G (target p (next mode n) Y V).
Proof.
 destruct mode;cbn [next] in *.
 1,2: pose proof (ArithmeticSuperdevelopmentSubstitutionArgumentAction.binder G p n x y v w (arguments F) N (transitive _ _ _ _ N (seed_room F)) X Z E A C) as P;
 eapply (use G p (Succ m) b d (Succ n) (Succ k) v w Y V (seed_room F) H);apply and_intro;[apply successor;exact J|apply and_intro;[apply successor_monotone;exact I|apply and_intro;[exact B|apply and_intro;[exact S|apply and_intro;[exact (and_left _ _ _ P)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ P))|apply and_intro;[exact (and_right _ _ _ (and_right _ _ _ P))|apply and_intro;assumption]]]]]]].
 eapply (use G p m b d n k x y Y V (seed_room F) H);apply and_intro;[exact J|apply and_intro;[exact I|apply and_intro;[exact B|apply and_intro;[exact S|apply and_intro;[exact X|apply and_intro;[exact Z|apply and_intro;[exact E|apply and_intro;[eapply replace_argument;[apply symmetry;exact A|exact L]|eapply replace_argument;[apply symmetry;exact C|exact R]]]]]]]]].
Defined.
Record data G p mode m n k x y a b c d l r:Type:=Data {
 frame:settings G p; premise:derives G (inputs p m (binary (tag mode) a b) (binary (tag mode) c d) n k x y l r);
 left:derives G (row p m a c);right:derives G (row p (next mode m) b d)}.
Arguments frame {G p mode m n k x y a b c d l r} _.
Arguments premise {G p mode m n k x y a b c d l r} _.
Ltac split_input H J I B S X Y E L R:=
 pose proof (and_left _ _ _ H) as J;pose proof (and_right _ _ _ H) as I;
 pose proof (and_right _ _ _ I) as B;apply and_left in I;
 pose proof (and_right _ _ _ B) as S;apply and_left in B;
 pose proof (and_right _ _ _ S) as X;apply and_left in S;
 pose proof (and_right _ _ _ X) as Y;apply and_left in X;
 pose proof (and_right _ _ _ Y) as E;apply and_left in Y;
 pose proof (and_right _ _ _ E) as L;apply and_left in E;
 pose proof (and_right _ _ _ L) as R;apply and_left in L.
Ltac send m h:=let E:=fresh in pose proof (m _ h) as E;
 first [rewrite inputs_rename in E|rewrite row_rename in E|rewrite target_rename in E|rewrite raw_rename in E|rewrite ArithmeticSubstitutionNodeView.point_rename in E|rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in E|rewrite fact_rename in E|cbn [rename_formula] in E];
 cbn [map rename_term] in E;rewrite ?binary_rename,?next_rename in E;exact E.
Definition lift G p mode m n k x y a b c d l r K f (z:move G K f) (P:data G p mode m n k x y a b c d l r):
 data K (ren f p) mode (rename_term f m) (rename_term f n) (rename_term f k) (rename_term f x) (rename_term f y)
 (rename_term f a) (rename_term f b) (rename_term f c) (rename_term f d) (rename_term f l) (rename_term f r).
Proof. destruct P as [F H L R];constructor;[exact (ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p K f z (ren f p) (fun _=>eq_refl) F)|send z H|send z L|send z R]. Defined.
Definition join G p mode m n k x y a b c d l r A B v C D w (P:data G p mode m n k x y a b c d l r)
 (H:derives G (point mode (p 7) (Succ (p 6)) k x a b l A B v)) (K:derives G (point mode (p 7) (Succ (p 6)) k y c d r C D w)):derives G (target p n l r).
Proof.
 destruct P as [F U hL hR];split_input U hJ hI hS hScoped hX hY hE hSL hSR.
 pose proof (ArithmeticScopeViews.node_children G mode (p 4) (p 5) m a b (scope_model G p F) hScoped) as hT.
 assert (N:derives G (Le n (p 13))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact hS]).
 pose proof (and_left _ _ _ H) as lview;pose proof (and_left _ _ _ K) as rview.
 assert (h:derives G (target p n A C)).
 { eapply (use G p m a c n k x y A C (seed_room F) hL);repeat first [exact hJ|exact hI|exact (left_price G p mode n a b hS)|exact (and_left _ _ _ hT)|exact hX|exact hY|exact hE|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ K)))|apply and_intro]. }
 pose proof (right_child G p mode m n k x y v w b d B D F hJ hI N (and_right _ _ _ hT) (right_price G p mode n a b hS) hX hY hE (and_left _ _ _ (and_right _ _ _ H)) (and_left _ _ _ (and_right _ _ _ K)) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ K))) hR) as i.
 assert (room:derives G (Le (ArithmeticWorkerBodyParallelProgram.query n (binary (tag mode) A B) (binary (tag mode) C D)) (p 10))).
 { apply head_room;[exact F|eapply transitive;[exact N|exact (seed_room F)]|eapply left_equality;[exact lview|exact (output_bound G p k x _ l hSL)]|eapply left_equality;[exact rview|exact (output_bound G p k y _ r hSR)]]. }
 eapply replace_target;[apply symmetry;exact lview|apply symmetry;exact rview|].
 destruct mode;[eapply (ArithmeticSuperdevelopment.binder G false)|eapply (ArithmeticSuperdevelopment.binder G true)|eapply ArithmeticSuperdevelopment.application];
 [exact (target_graph F)|exact h|exact i|exact room|exact (target_graph F)|exact h|exact i|exact room|exact (target_graph F)|exact h|exact i|exact room].
Defined.
Definition right_view G p mode m n k x y a b c d l r A B v (P:data G p mode m n k x y a b c d l r)
 (H:derives G (point mode (p 7) (Succ (p 6)) k x a b l A B v)):derives G (target p n l r).
Proof.
 pose proof (premise P) as h;split_input h hJ hI hS hT hX hY hE hL hR.
 eapply (ArithmeticSuperdevelopmentSubstitutionBeta.open_node G mode (p 6) (p 7) k y c d r);[exact (raw_model G p (frame P))|exact hR|].
 intros K f z C D w V;rewrite target_rename.
 eapply join;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ K f z P)|send z H|exact V].
Defined.
Definition complete G p mode m n k x y a b c d l r (P:data G p mode m n k x y a b c d l r):derives G (target p n l r).
Proof.
 pose proof (premise P) as h;split_input h hJ hI hS hT hX hY hE hL hR.
 eapply (ArithmeticSuperdevelopmentSubstitutionBeta.open_node G mode (p 6) (p 7) k x a b l);[exact (raw_model G p (frame P))|exact hL|].
 intros K f z A B v V;rewrite target_rename.
 eapply right_view;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ K f z P)|exact V].
Defined.
Theorem nodes G p mode m a b c d (F:settings G p) (hL:derives G (row p m a c)) (hR:derives G (row p (next mode m) b d)):derives G (row p m (binary (tag mode) a b) (binary (tag mode) c d)).
Proof. apply build;intros K f z n k x y l r H;rewrite !binary_rename in H.
 eapply complete;constructor;[exact (ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p K f z (ren f p) (fun _=>eq_refl) F)|exact H|send z hL|send z hR].
Qed.
End ArithmeticSuperdevelopmentSubstitutionActionNodes.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionActionNodes.nodes.
