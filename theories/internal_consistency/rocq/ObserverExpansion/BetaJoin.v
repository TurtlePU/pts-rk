(** Join recursive results at the original lambda, application and argument-list clauses.
    The square bound is closed under each witness constructor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticPairSquaring ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFactTransport ArithmeticDigitSubstitution.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftNodes.
From ObserverExpansion Require Import BetaInduction BetaLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation square:=ArithmeticPairSquaring.square.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation absw:=(unary CAbstraction).
Definition price_for P tag a F b q d:=BAll (square d)
 (Le (invoke (op tag) [sh a;sh F;sh b;sh q;Var 0]) (sh (new_bound P))).
Lemma price_ren P tag a F b q d f:rename_formula f (price_for P tag a F b q d)=
 price_for (map_terms (rn f) P) tag (rn f a) (rn f F) (rn f b) (rn f q) (rn f d).
Proof. unfold price_for,BAll;cbn [rename_formula];rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma price_sub P tag a F b q d s:subst_formula s (price_for P tag a F b q d)=
 price_for (map_terms (subst_term s) P) tag (subst_term s a) (subst_term s F) (subst_term s b) (subst_term s q) (subst_term s d).
Proof. unfold price_for,BAll;cbn [subst_formula];rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma reserve G P tag k a E F u b y q d (M:derives G (ready P)) (O:derives G (old P (op tag) [a;E;y;q;d]))
 (C:derives G (rawf P Substitute [k;u;b;y])) (A:derives G (aligned P k a E F u)):derives G (price_for P tag a F b q d).
Proof. apply all_intro,imp_intro;eapply (price_row _ (map_terms sh P) tag);[| | | |apply here].
 all:apply under;pose (mv:=fun Z (p:derives G Z)=>renaming G Z S p);first [move_row mv M|move_row mv O|move_row mv C|move_row mv A].
Qed.
Lemma spend G P tag a F b q d e (R:derives G (price_for P tag a F b q d)) (L:derives G (Le e (square d))):
 derives G (Le (invoke (op tag) [a;F;b;q;e]) (new_bound P)).
Proof. pose proof (all_elim _ _ e R) as h;unfold inst in h;cbn [subst_formula] in h;rewrite ArithmeticCallSyntax.invoke_subst in h;
 cbn [map subst_term replace_zero] in h;rewrite !instantiate_shift_term in h;exact (imp_elim _ _ _ h L). Qed.
Ltac carry mv h:=let v:=fresh in pose proof (mv _ h) as v;
 unfold formed,old,new,rawf in v;
 rewrite ?price_ren,?ready_ren,?models_ren,?aligned_ren,?prior_ren,?rebuilt_ren,?fact_rename in v;
 cbn [rename_formula rename_term map] in v;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in v;
 clear h;rename v into h.
Ltac output:=rewrite rebuilt_ren;rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename.
Ltac open_witness h mv e l row:=eapply use_rebuilt;[exact h|];let j:=fresh "J" in let f:=fresh "f" in intros j f e mv l row;output.
Lemma lambda G P a F A b xs q d (M:derives G (models P))
 (R:derives G (price_for P true a F (lam A b) (pair_term xs q) (absw d)))
 (Body:derives G (rebuilt P true a (cell F xs) b q d)):
 derives G (rebuilt P true a F (lam A b) (pair_term xs q) (absw d)).
Proof. open_witness Body mv e l row;carry mv M;carry mv R.
 pose (bound:=ArithmeticPairSquaring.unary_bound _ CAbstraction _ _ l).
 eapply save;[exact bound|eapply write_lam;[exact M|exact (spend _ _ _ _ _ _ _ _ _ R bound)|exact row]].
Qed.
Lemma application G P a F s u xs q d ds (M:derives G (models P))
 (R:derives G (price_for P true a F (app s u) q (pair_term xs (pair_term d ds)))) (X:derives G (new P Context [xs]))
 (Fn:derives G (rebuilt P true a F s (pair_term xs q) d)) (Arg:derives G (rebuilt P false a F u xs ds)):
 derives G (rebuilt P true a F (app s u) q (pair_term xs (pair_term d ds))).
Proof. open_witness Fn mv h l fn;carry mv Arg;carry mv R;carry mv X;carry mv M.
 open_witness Arg push t j arg;carry push l;carry push fn;carry push R;carry push X;carry push M.
 pose (inside:=ArithmeticPairSquaring.changed_tag _ _ _ _ _ l j).
 eapply save;[apply ArithmeticPairSquaring.changed_tag;[apply ArithmeticPairSquaring.lower|exact inside]|].
 eapply write_app;[exact M|eapply (spend _ _ true);[exact R|apply ArithmeticPairSquaring.changed_tag;[apply ArithmeticPairSquaring.lower|exact inside]]|exact X|exact fn|exact arg].
Qed.
Lemma cons G P a F b q xs d ds (M:derives G (models P))
 (R:derives G (price_for P false a F b (pair_term q xs) (pair_term d ds)))
 (Hd:derives G (rebuilt P true a F b q d)) (Tl:derives G (rebuilt P false a F b xs ds)):
 derives G (rebuilt P false a F b (pair_term q xs) (pair_term d ds)).
Proof. open_witness Hd mv h l headrow;carry mv Tl;carry mv R;carry mv M.
 open_witness Tl push t j tailrow;carry push l;carry push headrow;carry push R;carry push M.
 pose (bound:=ArithmeticPairSquaring.changed_tag _ _ _ _ _ l j).
 eapply save;[exact bound|eapply write_cons;[exact M|exact (spend _ _ _ _ _ _ _ _ _ R bound)|exact headrow|exact tailrow]].
Qed.
