(** A whole superdevelopment edge commutes with an open de Bruijn shift.
    The same source, shift, raw-substitution and destination models serve
    every induction branch, including contractions at computed heads. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticShiftFunctionality ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionShiftNodes ArithmeticSuperdevelopmentSubstitutionShiftBeta ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules.ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentSubstitutionShiftSyntax.ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionShiftModels.ArithmeticSuperdevelopmentSubstitutionShiftModels.
Local Abbreviation shift_nodes:=ArithmeticSuperdevelopmentSubstitutionShiftNodes.complete.
Local Abbreviation shift_beta:=ArithmeticSuperdevelopmentSubstitutionShiftBeta.complete.
Local Ltac carry m h:=ArithmeticSuperdevelopmentSubstitutionShiftNodes.send m h.
Definition identity G p n t (F:settings G p) (O:derives G (observed p n t t)):derives G (row p n t t).
Proof.
 apply build;intros K f m k x y s j a b.
 pose (q:=ren f p);pose proof (lift G p K f m q (fun _=>eq_refl) F) as ff.
 assert (e:derives K (Eq x y)) by (eapply ArithmeticShiftFunctionality.shift_unique;[exact (shift_model ff)|exact a|exact b]).
 eapply ArithmeticSuperdevelopmentSubstitutionShiftNodes.new_target;
 [apply eq_reflexivity|exact e|eapply ArithmeticSuperdevelopment.refl;[exact (target_graph ff)|eapply (head_bound K q (rename_term f n) (rename_term f t) (rename_term f t) k);[exact ff|carry m O|exact a|exact a]]].
Defined.
Definition nodes G p mode n a b c d (F:settings G p) (O:derives G (observed p n (binary (tag mode) a b) (binary (tag mode) c d)))
 (L:derives G (row p n a c)) (R:derives G (row p (next mode n) b d)):derives G (row p n (binary (tag mode) a b) (binary (tag mode) c d)).
Proof.
 apply build;intros K f m k x y sc0 j t u;rewrite binary_rename in sc0,t,u.
 eapply (shift_nodes K (ren f p) mode (rename_term f n) k (rename_term f a) (rename_term f b) (rename_term f c) (rename_term f d) x y).
 constructor;[exact (lift G p K f m (ren f p) (fun _=>eq_refl) F)|carry m O|exact sc0|exact j|exact t|exact u|carry m L|carry m R].
Defined.
Definition contraction G p n f u a b v s (F:settings G p) (O:derives G (observed p n (binary TApp f u) s))
 (L:derives G (observed p n f (binary TLam a b))) (R:derives G (observed p n u v))
 (B:derives G (ArithmeticSuperdevelopmentSubstitutionShiftBeta.raw p v b s))
 (A:derives G (row p n f (binary TLam a b))) (U:derives G (row p n u v)):derives G (row p n (binary TApp f u) s).
Proof.
 apply build;intros K g m k x y sc0 j t z;rewrite binary_rename in sc0,t.
 eapply (shift_beta K (ren g p) (rename_term g n) k (rename_term g f) (rename_term g u) (rename_term g a) (rename_term g b) (rename_term g v) (rename_term g s) x y).
 constructor;[exact (lift G p K g m (ren g p) (fun _=>eq_refl) F)|exact j|exact sc0|carry m O|carry m L|carry m R|pose proof (m _ B) as e;rewrite ArithmeticSuperdevelopmentSubstitutionShiftBeta.raw_rename in e;exact e|exact t|exact z|carry m A|carry m U].
Defined.
Definition rules G p (F:settings G p):algebra G claim p.
Proof.
 intros K g m q ep k s bound O D IH;pose proof (lift G p K g m q ep F) as ff.
 destruct k;[eapply identity;[exact ff|exact O]| | | |].
 1-3: destruct IH as [l r];first [eapply (nodes K q PiNode)|eapply (nodes K q LamNode)|eapply (nodes K q AppNode)];[exact ff|exact O|exact l|exact r].
 destruct D as [l [r b]],IH as [a u];exact (contraction K q (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) ff O l r b a u).
Defined.
Theorem shift G p n t u k x y (F:settings G p) (O:derives G (observed p n t u))
 (S0:derives G (sc p n t)) (J:derives G (Le k n)) (A:derives G (slide p k t x)) (B:derives G (slide p k u y)):derives G (target p (Succ n) x y).
Proof. exact (use G p n t u k x y (ArithmeticSuperdevelopmentSubstitutionRules.induction G claim p (source_graph F) (rules G p F) n t u O) S0 J A B). Qed.
End ArithmeticSuperdevelopmentSubstitutionShift.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionShift.shift.
