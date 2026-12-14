(** Inversion of the actual fixed transition. A witnessed beta yields both
    real child transitions, the raw substitution and the genuine stamp copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassInversion.
Module ArithmeticLiftedPassCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Definition observations (p:fs) k s:=match k with Leaf _=>Eq Zero Zero|Beta=>And (first p k s) (And (second p k s)(And (actual_copy p s)(beta_op p s)))|_=>And (first p k s)(second p k s) end.
Definition callback G p n t l u a X:=forall K f,ext G K f->forall k (s:fs),
 derives K (Eq (s 0)(rn f n))->derives K (Eq (source k s)(rn f t))->derives K (Eq (old k s)(rn f l))->derives K (Eq (dest k s)(rn f u))->derives K (Eq (label k s)(rn f a))->derives K (observations (ren f p) k s)->derives K (rename_formula f X).
Definition bounded_callback G p n t l u a X:=forall K f,ext G K f->forall k (s:fs),(forall i,i<arity k->derives K (Le (s i)(rn f(p 0))))->
 derives K (Eq (s 0)(rn f n))->derives K (Eq (source k s)(rn f t))->derives K (Eq (old k s)(rn f l))->derives K (Eq (dest k s)(rn f u))->derives K (Eq (label k s)(rn f a))->derives K (observations (ren f p) k s)->derives K (rename_formula f X).
Definition fields k (s:fs):=[s 0;source k s;old k s;dest k s;label k s].
Definition each_bounded G p k n t l u a X (M:derives G (tables p)) (go:bounded_callback G p n t l u a X):branch (clause k) G (p 0)(p 2)(Succ(p 3))(p 1)(Succ(p 0))(query n t l u a) X.
Proof.
 unfold branch,raise;pose (f:=fun i=>arity k+i);match goal with |-derives (?F :: ?K) _=>pose (m:=ArithmeticFusedZeroFrameWitnesses.raised (arity k) (p 0) G F) end.
 eapply (go _ f m k Var);[intros i h;apply under;exact (ArithmeticClauseAssignments.variable_bound (arity k)(p 0) G i h)|..].
 1-5: match goal with |-derives _ (Eq ?x _) =>first [eapply (argument _ (clause k) _ _ _ _ Shift (fields k Var) [n;t;l;u;a] 0)|eapply (argument _ (clause k) _ _ _ _ Shift (fields k Var) [n;t;l;u;a] 1)|eapply (argument _ (clause k) _ _ _ _ Shift (fields k Var) [n;t;l;u;a] 2)|eapply (argument _ (clause k) _ _ _ _ Shift (fields k Var) [n;t;l;u;a] 3)|eapply (argument _ (clause k) _ _ _ _ Shift (fields k Var) [n;t;l;u;a] 4)];[destruct k as [[]|[]|[]|];reflexivity|apply here] end.
 pose proof (m _ M) as mm;unfold tables in mm;rewrite ArithmeticLiftedPassProgram.model_ren in mm.
 destruct k as [v|v|v|];cbn [observations];[apply eq_reflexivity|destruct v;apply and_intro|destruct v;apply and_intro|apply and_intro;[|apply and_intro;[|apply and_intro]]].
 all: first [eapply (recursive_premise _ _ (p 2)(Succ(p 3))(p 1)(Succ(p 0))(query n t l u a) 0);[cbn;lia|reflexivity|apply here]|eapply (recursive_premise _ _ (p 2)(Succ(p 3))(p 1)(Succ(p 0))(query n t l u a) 1);[cbn;lia|reflexivity|apply here]|eapply ArithmeticLiftedPassInversion.copy;[exact mm|eapply (recursive_premise _ _ (p 2)(Succ(p 3))(p 1)(Succ(p 0))(query n t l u a) 2);[cbn;lia|reflexivity|apply here]]|eapply (external_premise _ _ (p 2)(Succ(p 3))(p 1)(Succ(p 0))(query n t l u a) 0);[cbn;lia|reflexivity|apply here]].
Defined.
Definition each G p k n t l u a X (M:derives G (tables p)) (go:callback G p n t l u a X):branch (clause k) G (p 0)(p 2)(Succ(p 3))(p 1)(Succ(p 0))(query n t l u a) X.
Proof. eapply each_bounded;[exact M|];intros J f m q s _;exact (go J f m q s). Defined.
Theorem invert G p n t l u a X (M:derives G (tables p))(O:derives G (seen p n t l u a))(go:callback G p n t l u a X):derives G X.
Proof. eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticLiftedPassInversion.pass G p n t l u a M O)]. unfold program,kinds;cbn [map];repeat split;try exact tt;try (apply each;[exact M|exact go]).
Qed.
Theorem invert_bounded G p n t l u a X (M:derives G (tables p))(O:derives G (seen p n t l u a))(go:bounded_callback G p n t l u a X):derives G X.
Proof. eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticLiftedPassInversion.pass G p n t l u a M O)]. unfold program,kinds;cbn [map];repeat split;try exact tt;try (apply each_bounded;[exact M|exact go]). Qed.
End ArithmeticLiftedPassCases.
Print Assumptions ArithmeticLiftedPassCases.invert.
