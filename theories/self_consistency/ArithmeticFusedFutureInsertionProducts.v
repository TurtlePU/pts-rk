(** Stable typing of a constructed product at all inserted contexts, with
    direct access to the earlier stable domain and codomain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureModalProducts ArithmeticFusedFutureModalWorld.
Module ArithmeticFusedFutureInsertionProducts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module General:=ArithmeticFusedFutureModalProducts.ArithmeticFusedFutureModalProducts.
Local Abbreviation plain:=ArithmeticFusedFutureModalWorld.Plain.
Local Abbreviation tr:=rename_term.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation w:=ArithmeticFusedFutureInsertions.world.
Local Abbreviation f:=ArithmeticFusedFutureInsertions.all.
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation req:=ArithmeticFusedFutureInsertions.possible.
Local Abbreviation ext x a:=(binary GExtend x a).
Local Abbreviation sort a:=(unary TSort a).
Local Abbreviation ctx P n D:=(fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Local Abbreviation grd P g i:=(fact (src_original P) (Succ (src_bound P)) Natural [g;i]).
Local Abbreviation nf P n A:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation read P n A c:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;A;c;A]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition domain P n D A a av c:=And (ctx P n D) (And (ctx P (Succ n) (ext D A)) (And (nf P n A) (And (read P n A c)
 (And (grd P a av) (And (Le (sort a) (src_bound P)) (f P n D A (sort a))))))).
Definition codomain P n D A B b bv:=And (grd P b bv) (And (Le (sort b) (src_bound P)) (f P (Succ n) (ext D A) B (sort b))).
Definition data P n D A B a av b bv c cv q:=And (domain P n D A a av q) (And (codomain P n D A B b bv) (And (grd P c cv) (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv]))).
Lemma domain_ren P n D A a av c r:rename_formula r (domain P n D A a av c)=domain (rename_parameters r P) (tr r n) (tr r D) (tr r A) (tr r a) (tr r av) (tr r c).
Proof. unfold domain;cbn [rename_formula];rewrite !fact_rename,ArithmeticFusedFutureInsertions.all_ren;cbn [rename_term map];rewrite !ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma codomain_ren P n D A B b bv r:rename_formula r (codomain P n D A B b bv)=codomain (rename_parameters r P) (tr r n) (tr r D) (tr r A) (tr r B) (tr r b) (tr r bv).
Proof. unfold codomain;cbn [rename_formula];rewrite fact_rename,ArithmeticFusedFutureInsertions.all_ren;cbn [rename_term map];rewrite !ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma data_ren P n D A B a av b bv c cv q r:rename_formula r (data P n D A B a av b bv c cv q)=data (rename_parameters r P) (tr r n) (tr r D) (tr r A) (tr r B) (tr r a) (tr r av) (tr r b) (tr r bv) (tr r c) (tr r cv) (tr r q).
Proof. unfold data;cbn [rename_formula];rewrite domain_ren,codomain_ren,!fact_rename;reflexivity. Qed.
Definition generic_domain G P n D A a av q (v:derives G (domain P n D A a av q)):derives G (General.domain (plain P) n D A a av q).
Proof. apply and_intro;[apply eq_reflexivity|exact v]. Defined.
Definition generic_data G P n D A B a av b bv c cv q (v:derives G (data P n D A B a av b bv c cv q)):derives G (General.data (plain P) n D A B a av b bv c cv q).
Proof. apply and_intro;[eapply generic_domain;field v|eapply and_right;exact v]. Defined.
Section Virtual.
Variables (G:list formula) (P:parameters) (d I k E n D A B a av b bv q x y:term).
Let Q:=ArithmeticTypingOffsetReamount.at_amount P d I.
Variables (hp:derives G (valid P)) (loc:derives G (w P d I n D k E))
 (DA:derives G (domain P n D A a av q)) (DB:derives G (codomain P n D A B b bv))
 (xa:derives G (sh P k d A x)) (yb:derives G (sh P (Succ k) d B y)).
Let hq:=ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp loc.
Definition domain_value:derives G (ty (out P) (Add n d) E x (sort a)).
Proof. eapply (General.domain_value G (plain P) d I k E n D A a av q x);first [eassumption|apply generic_domain;exact DA]. Defined.
Definition child:derives G (w P d I (Succ n) (ext D A) (Succ k) (ext E x)).
Proof. eapply (General.child G (plain P) d I k E n D A a av q x);first [eassumption|apply generic_domain;exact DA]. Defined.
Definition body_value:derives G (ty (out P) (Succ (Add n d)) (ext E x) y (sort b)).
Proof. eapply (General.body_value G (plain P) d I k E n D A B a av b bv q x y);first [eassumption|apply generic_domain;exact DA]. Defined.
Definition product_values c cv (gc:derives G (grd P c cv)) (mx:derives G (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv]))
 (paid:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [Add n d;E;binary TPi x y;sort c]) (out_aux_bound P))):
 derives G (ty (out P) (Add n d) E (binary TPi x y) (sort c)).
Proof. eapply (General.product_values G (plain P) d I k E n D A B a av b bv q x y hp loc (generic_domain _ _ _ _ _ _ _ _ DA) DB xa yb c cv);eassumption. Defined.
End Virtual.
Definition at_product G P d I k E n D A B a av b bv c cv q u V (hp:derives G (valid P))
 (h:derives G (data P n D A B a av b bv c cv q)) (call:derives G (req P n D (binary TPi A B) (sort c) d I k E u V)):
 derives G (ty (out P) (Add n d) E u V).
Proof. eapply (General.at_product G (plain P) d I k E n D A B a av b bv c cv q u V);first [eassumption|apply generic_data;exact h]. Defined.
Definition product G P n D A B a av b bv c cv q (hp:derives G (valid P)) (h:derives G (data P n D A B a av b bv c cv q)):derives G (f P n D (binary TPi A B) (sort c)).
Proof. eapply (General.product G (plain P) n D A B a av b bv c cv q);first [eassumption|apply generic_data;exact h]. Defined.
End ArithmeticFusedFutureInsertionProducts.
Print Assumptions ArithmeticFusedFutureInsertionProducts.product.
