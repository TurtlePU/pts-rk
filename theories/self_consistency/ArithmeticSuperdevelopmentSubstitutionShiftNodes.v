(** Ordinary binder/application congruence under a shared weakening cutoff.
    Both output child pairs are recovered from the original Shift facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionShiftSyntax.ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionShiftModels.ArithmeticSuperdevelopmentSubstitutionShiftModels.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Lemma sc_rename p n t f:rename_formula f (sc p n t)=sc (ren f p) (rename_term f n) (rename_term f t).
Proof. apply fact_rename. Qed.
Lemma slide_rename p k t u f:rename_formula f (slide p k t u)=slide (ren f p) (rename_term f k) (rename_term f t) (rename_term f u).
Proof. apply fact_rename. Qed.
Lemma target_rename p n t u f:rename_formula f (target p n t u)=target (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. apply ArithmeticWorkerBodyParallelProgram.pass_rename. Qed.
Lemma obs_rename p n t u f:rename_formula f (observed p n t u)=observed (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. apply ArithmeticWorkerBodyParallelProgram.pass_rename. Qed.
Lemma row_rename p n t u f:rename_formula f (row p n t u)=row (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. apply (test_rename claim). Qed.
Definition new_slide G p k t u v (E:derives G (Eq u v)) (A:derives G (slide p k t u)):derives G (slide p k t v).
Proof. eapply ArithmeticFactTransport.transport;[|exact A];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|exact tt]]]. Defined.
Definition new_target G p n t t' u u' (T:derives G (Eq t t')) (U:derives G (Eq u u')) (A:derives G (target p n t u)):derives G (target p n t' u').
Proof. eapply ArithmeticFactTransport.transport;[|exact A];split;[apply eq_reflexivity|split;[exact T|split;[exact U|exact tt]]]. Defined.
Record data G p m n k a b c d x y:Type:=Data {
 frame:settings G p; obs:derives G (observed p n (binary (tag m) a b) (binary (tag m) c d));
 scoped:derives G (sc p n (binary (tag m) a b));cut:derives G (Le k n);
 first:derives G (slide p k (binary (tag m) a b) x);second:derives G (slide p k (binary (tag m) c d) y);
 left:derives G (row p n a c);right:derives G (row p (next m n) b d)}.
Arguments frame {G p m n k a b c d x y} _.
Arguments first {G p m n k a b c d x y} _.
Arguments second {G p m n k a b c d x y} _.
Ltac send m H:=let E:=fresh in pose proof (m _ H) as E;
 first [rewrite obs_rename in E|rewrite sc_rename in E|rewrite slide_rename in E|rewrite row_rename in E|rewrite target_rename in E|cbn [rename_formula] in E];
 cbn [rename_term] in E;rewrite ?binary_rename,?next_rename in E;exact E.
Definition lift G p m n k a b c d x y K f (z:move G K f) (P:data G p m n k a b c d x y):
 data K (ren f p) m (rename_term f n) (rename_term f k) (rename_term f a) (rename_term f b) (rename_term f c) (rename_term f d) (rename_term f x) (rename_term f y).
Proof. destruct P as [F O S J A B L R];constructor;[exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.lift G p K f z (ren f p) (fun _=>eq_refl) F)|send z O|send z S|exact (z _ J)|send z A|send z B|send z L|send z R]. Defined.
Definition join G p m n k a b c d x y X Y U V (P:data G p m n k a b c d x y)
 (e:derives G (Eq x (binary (tag m) X Y))) (f:derives G (Eq y (binary (tag m) U V)))
 (sx:derives G (slide p k a X)) (sy:derives G (slide p (next m k) b Y)) (su:derives G (slide p k c U)) (sv:derives G (slide p (next m k) d V)):derives G (target p (Succ n) x y).
Proof.
 destruct P as [F O S J A B L R].
 pose proof (ArithmeticScopeViews.node_children G m (p 4) (p 5) n a b (scope_model F) S) as scopes.
 pose proof (use G p n a c k X U L (and_left _ _ _ scopes) J sx su) as t.
 assert (j:derives G (Le (next m k) (next m n))) by (destruct m;first [exact J|apply successor_monotone;exact J]).
 pose proof (use G p (next m n) b d (next m k) Y V R (and_right _ _ _ scopes) j sy sv) as u.
 pose proof (head_bound G p n _ _ k _ _ F O (new_slide G p k _ _ _ e A) (new_slide G p k _ _ _ f B)) as h.
 eapply new_target;[apply symmetry;exact e|apply symmetry;exact f|].
 destruct m;[eapply (ArithmeticSuperdevelopment.binder G false)|eapply (ArithmeticSuperdevelopment.binder G true)|eapply ArithmeticSuperdevelopment.application];
 [exact (target_graph F)|exact t|exact u|exact h|exact (target_graph F)|exact t|exact u|exact h|exact (target_graph F)|exact t|exact u|exact h].
Defined.
Definition right_view G p m n k a b c d x y X Y (P:data G p m n k a b c d x y)
 (e:derives G (Eq x (binary (tag m) X Y))) (sx:derives G (slide p k a X)) (sy:derives G (slide p (next m k) b Y)):derives G (target p (Succ n) x y).
Proof.
 eapply node_view;[exact (frame P)|exact (second P)|];intros K f z U V eqy su sv;rewrite target_rename;cbn [rename_term].
 eapply (join K (ren f p) m (rename_term f n) (rename_term f k));[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ z P)|send z e|exact eqy|send z sx|send z sy|exact su|exact sv].
Defined.
Definition complete G p m n k a b c d x y (P:data G p m n k a b c d x y):derives G (target p (Succ n) x y).
Proof.
 eapply node_view;[exact (frame P)|exact (first P)|];intros K f z X Y eqx sx sy;rewrite target_rename;cbn [rename_term].
 eapply (right_view K (ren f p) m (rename_term f n) (rename_term f k));[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ z P)|exact eqx|exact sx|exact sy].
Defined.
End ArithmeticSuperdevelopmentSubstitutionShiftNodes.
