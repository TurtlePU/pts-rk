(** A single finite scope checker handles every constructor, including all
    intermediate computed lambdas, in an arbitrary observed superdevelopment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticSubstitutionScope ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules.ArithmeticSuperdevelopmentSubstitutionRules.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation scoped T W n t:=(fact T (Succ W) Scope [n;t]).
Local Abbreviation ceiling:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation capacity:=ArithmeticScopePolynomialRecovery.capacity.
Definition sc (p:nat->term) n t:=scoped (p 7) (p 6) n t.
Definition property (p:nat->term) n t u:=Imp (sc p n t) (sc p n u).
Definition claim:motive.
Proof.
 refine (Motive property _ _ _ _).
 - intros;apply bounded_imp;apply fact_bounded.
 - intros p q n t u E;unfold property,sc;rewrite (E 6),(E 7);reflexivity.
 - intros p n t u f;unfold property,sc;cbn [rename_formula];rewrite !fact_rename;reflexivity.
 - intros p n t u f;unfold property,sc;cbn [subst_formula];rewrite !fact_subst;reflexivity.
Defined.
Record settings G (p:nat->term):Type:=Ready {
 width:p 3=Succ (p 8);
 original:derives G (check (p 8) (p 2) (p 3));
 small:derives G (check (p 4) (p 5) (Succ (p 4)));
 large:derives G (check (p 6) (p 7) (Succ (p 6)));
 original_room:derives G (Le (p 8) (p 4));
 small_room:derives G (Le (capacity (ceiling (Succ (p 0)))) (p 4));
 large_room:derives G (Le (ceiling (p 4)) (p 6))}.
Definition lift G p K f (m:ArithmeticFusedZeroFrameWitnesses.move G K f) q (e:forall i,q i=rename_term f (p i)) (F:settings G p):settings K q.
Proof.
 destruct F as [w a b c d h j];constructor;repeat rewrite e.
 - rewrite w;reflexivity.
 - pose proof (m _ a) as H;rewrite model_rename in H;exact H.
 - pose proof (m _ b) as H;rewrite model_rename in H;exact H.
 - pose proof (m _ c) as H;rewrite model_rename in H;exact H.
 - exact (m _ d).
 - pose proof (m _ h) as H;cbn [rename_formula] in H;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename in H;exact H.
 - pose proof (m _ j) as H;cbn [rename_formula] in H;rewrite ArithmeticScopeCarrier.scope_limit_rename in H;exact H.
Defined.
Definition weaken G p F (J:settings G p):settings (F::G) p.
Proof. destruct J;constructor;first [assumption|apply under;assumption]. Defined.
Definition field G p n t u j (O:derives G (observed p n t u)):derives G (Le (nth j [n;t;u] Zero) (p 0)).
Proof. apply reflects;exact (field_bound G (p 1) (Succ (p 0)) Context [n;t;u] j O). Defined.
Definition fixed_node G p mode n a b x y (F:settings G p) (O:derives G (observed p n (binary (tag mode) a b) (binary (tag mode) x y)))
 (L:derives G (property p n a x)) (R:derives G (property p (next mode n) b y)):derives G (property p n (binary (tag mode) a b) (binary (tag mode) x y)).
Proof.
 destruct F as [w orig sm big H0 J B].
 assert (V:derives G (Le (p 0) (p 4))).
 { eapply ArithmeticCallBounds.forget_successor,ArithmeticScopeCarrier.carrier_bound;exact (ArithmeticScopePolynomialRecovery.data_cover _ _ _ J). }
 apply imp_intro;pose proof (ArithmeticScopeViews.node_children _ mode (p 6) (p 7) n a b (under _ _ _ big) (here _ _)) as S0.
 eapply (ArithmeticScopeConstructors.node _ mode);[apply under;exact big|eapply imp_elim;[apply under;exact L|eapply and_left;exact S0]|eapply imp_elim;[apply under;exact R|eapply and_right;exact S0]|].
 apply under;eapply ArithmeticScopeCarrier.head_bound;[exact B|eapply transitive;[exact (field G p n _ _ 0 O)|exact V]|eapply transitive;[exact (field G p n _ _ 2 O)|exact V]].
Defined.
Definition beta G p n f a ann b u y (F:settings G p)
 (B:derives G (fact (p 2) (p 3) Substitute [Zero;u;b;y]))
 (N:derives G (Le n (p 0))) (T:derives G (Le b (p 0)))
 (L:derives G (property p n f (binary TLam ann b))) (R:derives G (property p n a u)):derives G (property p n (binary TApp f a) y).
Proof.
 destruct F as [w o S M bound C W];rewrite w in o,B.
 apply imp_intro;pose proof (ArithmeticScopeViews.node_children _ AppNode (p 6) (p 7) n f a (under _ _ _ M) (here _ _)) as F.
 pose proof (imp_elim _ _ _ (under _ _ _ L) (and_left _ _ _ F)) as H.
 pose proof (imp_elim _ _ _ (under _ _ _ R) (and_right _ _ _ F)) as U.
 pose proof (and_right _ _ _ (ArithmeticScopeViews.node_children _ LamNode (p 6) (p 7) n ann b (under _ _ _ M) H)) as B0.
 eapply (ArithmeticSubstitutionScope.scope_substitute _ (p 4) (p 6) (p 5) (p 7) n Zero u b y).
 - apply under;exact W.
 - apply under;exact S.
 - apply under;exact M.
 - apply ArithmeticOrderDeductions.zero.
 - eapply (ArithmeticScopePolynomialRecovery.from_fields _ (p 6) (p 7) (p 4) (p 5) (Succ (p 0)));
   [apply under;exact M|apply under;exact S|apply under;exact C|exact B0|apply successor_monotone,under;exact N|apply under,successor_right;exact T].
 - exact U.
 - apply under;eapply ArithmeticModelCarrier.original_fact;[exact bound|exact o|exact S|exact B].
Defined.
Definition rules G p (F:settings G p):algebra G claim p.
Proof.
 intros K f m q e k s bound O D IH.
 pose proof (lift G p K f m q e F) as ff;destruct k;[apply imp_intro,here| | | |].
 1-3: destruct IH as [L R];first [eapply (fixed_node K q PiNode)|eapply (fixed_node K q LamNode)|eapply (fixed_node K q AppNode)];[exact ff|exact O|exact L|exact R].
 destruct D as [_ [_ B]],IH as [L R];eapply (beta K q (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6));[exact ff|exact B|apply bound;cbn;lia|apply bound;cbn;lia|exact L|exact R].
Defined.
Definition preserve G p n t u (M:derives G (checked p)) (F:settings G p) (D:derives G (observed p n t u)) (S:derives G (sc p n t)):derives G (sc p n u).
Proof. exact (imp_elim _ _ _ (ArithmeticSuperdevelopmentSubstitutionRules.induction G claim p M (rules G p F) n t u D) S). Defined.
Definition auxiliary V B:=Add B (capacity (ceiling (Succ V))).
Definition limit V B:=ceiling (auxiliary V B).
Lemma aux_rename V B f:rename_term f (auxiliary V B)=auxiliary (rename_term f V) (rename_term f B).
Proof. unfold auxiliary;cbn [rename_term];rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma limit_rename V B f:rename_term f (limit V B)=limit (rename_term f V) (rename_term f B).
Proof. unfold limit;rewrite ArithmeticScopeCarrier.scope_limit_rename,aux_rename;reflexivity. Qed.
Definition slots V D B R W T C i:=match i with 0=>V|1=>D|2=>R|3=>Succ B|4=>auxiliary V B|5=>C|6=>W|7=>T|_=>B end.
Theorem original_scope G V D B R W T n t u (M:derives G (ArithmeticSuperdevelopment.model V R (Succ B) D))
 (O:derives G (check B R (Succ B))) (P:derives G (check W T (Succ W))) (H:derives G (Le (limit V B) W))
 (A:derives G (ArithmeticWorkerBodyParallelProgram.pass V D n t u)) (S0:derives G (fact T (Succ W) Scope [n;t])):derives G (fact T (Succ W) Scope [n;u]).
Proof.
 pose (C:=auxiliary V B);eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G C (Succ C))|].
 pose (p:=slots (shift_term V) (shift_term D) (shift_term B) (shift_term R) (shift_term W) (shift_term T) (Var 0)).
 pose proof (renaming _ _ S M) as m;rewrite ArithmeticSuperdevelopment.model_rename in m.
 pose proof (renaming _ _ S O) as o;rewrite model_rename in o;pose proof (renaming _ _ S P) as big;rewrite model_rename in big.
 pose proof (renaming _ _ S H) as h;cbn [rename_formula] in h;rewrite limit_rename in h.
 pose proof (renaming _ _ S A) as a;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in a;pose proof (renaming _ _ S S0) as src;rewrite fact_rename in src.
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term];eapply (preserve _ p (shift_term n) (shift_term t) (shift_term u));[apply under;exact m| |apply under;exact a|apply under;exact src].
 constructor;[reflexivity|apply under;exact o| |apply under;exact big|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|apply under;exact h].
 match goal with |-derives ?K _=>change (derives K (check (auxiliary (rename_term S V) (rename_term S B)) (Var 0) (Succ (auxiliary (rename_term S V) (rename_term S B))))) end;rewrite <-aux_rename;exact (and_right _ _ _ (here _ _)).
Qed.
End ArithmeticSuperdevelopmentSubstitutionScope.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionScope.original_scope.
