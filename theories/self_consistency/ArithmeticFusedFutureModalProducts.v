(** Stable typing of a constructed product at all inserted contexts, with
    direct access to the earlier stable domain and codomain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureModalWorld.
Module ArithmeticFusedFutureModalProducts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module MW:=ArithmeticFusedFutureModalWorld.ArithmeticFusedFutureModalWorld.
Import MW.
Implicit Type P:MW.parameters.
Local Abbreviation tr:=rename_term.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation w:=MW.world.
Local Abbreviation f:=MW.all.
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation req:=MW.possible.
Local Abbreviation ext x a:=(binary GExtend x a).
Local Abbreviation sort a:=(unary TSort a).
Local Abbreviation ctx P n D:=(fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Local Abbreviation grd P g i:=(fact (src_original P) (Succ (src_bound P)) Natural [g;i]).
Local Abbreviation nf P n A:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation read P n A c:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;A;c;A]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition domain P n D A a av c:=And (MW.guard P n A) (And (ctx P n D) (And (ctx P (Succ n) (ext D A)) (And (nf P n A) (And (read P n A c)
 (And (grd P a av) (And (Le (sort a) (src_bound P)) (f P n D A (sort a)))))))).
Definition codomain P n D A B b bv:=And (grd P b bv) (And (Le (sort b) (src_bound P)) (f P (Succ n) (ext D A) B (sort b))).
Definition data P n D A B a av b bv c cv q:=And (domain P n D A a av q) (And (codomain P n D A B b bv) (And (grd P c cv) (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv]))).
Lemma domain_ren P n D A a av c r:rename_formula r (domain P n D A a av c)=domain (MW.ren r P) (tr r n) (tr r D) (tr r A) (tr r a) (tr r av) (tr r c).
Proof. unfold domain;cbn [rename_formula];rewrite MW.guard_ren,!fact_rename,MW.all_ren;cbn [rename_term map];rewrite !ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename;try rewrite !MW.core_ren;reflexivity. Qed.
Lemma codomain_ren P n D A B b bv r:rename_formula r (codomain P n D A B b bv)=codomain (MW.ren r P) (tr r n) (tr r D) (tr r A) (tr r B) (tr r b) (tr r bv).
Proof. unfold codomain;cbn [rename_formula];rewrite fact_rename,MW.all_ren;cbn [rename_term map];rewrite !ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;try rewrite !MW.core_ren;reflexivity. Qed.
Lemma data_ren P n D A B a av b bv c cv q r:rename_formula r (data P n D A B a av b bv c cv q)=data (MW.ren r P) (tr r n) (tr r D) (tr r A) (tr r B) (tr r a) (tr r av) (tr r b) (tr r bv) (tr r c) (tr r cv) (tr r q).
Proof. unfold data;cbn [rename_formula];rewrite domain_ren,codomain_ren,!fact_rename;try rewrite !MW.core_ren;reflexivity. Qed.
Section Virtual.
Variables (G:list formula) (P:MW.parameters) (d I k E n D A B a av b bv q x y:term).
Let Q:=ArithmeticTypingOffsetReamount.at_amount P d I.
Variables (hp:derives G (valid P)) (loc:derives G (w P d I n D k E))
 (DA:derives G (domain P n D A a av q)) (DB:derives G (codomain P n D A B b bv))
 (xa:derives G (sh P k d A x)) (yb:derives G (sh P (Succ k) d B y)).
Let hq:=MW.admissible _ _ _ _ _ _ _ _ hp loc.
Definition domain_value:derives G (ty (out P) (Add n d) E x (sort a)).
Proof. eapply (MW.use G P n D A (sort a) d I k E);[field DA|unfold req;apply and_intro;[exact loc|apply and_intro;[exact xa|]]].
 eapply (MW.grade_shift _ P d I n D k E a av);[exact hp|exact loc|field DA|field DA|field DA]. Defined.
Definition child:derives G (w P d I (Succ n) (ext D A) (Succ k) (ext E x)).
Proof. eapply (MW.extended _ P d I n D k E A x);[exact hp|exact loc| |field DA|exact xa|field DA].
 eapply (ArithmeticFusedFutureInsertionBinder.extend _ P d I n D k E A x a av);[exact hp|exact (MW.plain _ _ _ _ _ _ _ _ loc)|field DA|exact xa|field DA|field DA|exact domain_value]. Defined.
Definition body_value:derives G (ty (out P) (Succ (Add n d)) (ext E x) y (sort b)).
Proof.
 eapply ArithmeticFactTransport.transport;[|eapply (MW.use _ P (Succ n) (ext D A) B (sort b) d I (Succ k) (ext E x) y (sort b))].
 - split;[apply ArithmeticSuccessorDeductions.left_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - field DB.
 - unfold req;apply and_intro;[exact child|apply and_intro;[exact yb|]]. eapply (MW.grade_shift _ P d I (Succ n) (ext D A) (Succ k) (ext E x) b bv);[exact hp|exact child|field DA|field DB|field DB].
Defined.
Definition product_values c cv (gc:derives G (grd P c cv)) (mx:derives G (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv]))
 (paid:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [Add n d;E;binary TPi x y;sort c]) (out_aux_bound P))):
 derives G (ty (out P) (Add n d) E (binary TPi x y) (sort c)).
Proof.
 eapply ArithmeticTypingOffsetReadbackConstructors.product;
 [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ Q hq)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q hq)|exact domain_value|
 exact (ArithmeticTypingOffsetTransport.readback_transport G Q n k A q A x x hq (ArithmeticTypingOffsetTransport.cutoff _ Q n D k E hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ loc))) ltac:(field DA) xa xa)|
 exact body_value|exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [a;av] hq ltac:(field DA))|exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [b;bv] hq ltac:(field DB))|
 exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [c;cv] hq gc)|exact (ArithmeticTypingOffsetModels.old_fact _ Q Maximum [Succ av;bv;cv] hq mx)|exact paid].
Defined.
End Virtual.
Definition at_product G P d I k E n D A B a av b bv c cv q u V (hp:derives G (valid P))
 (h:derives G (data P n D A B a av b bv c cv q)) (call:derives G (req P n D (binary TPi A B) (sort c) d I k E u V)):
 derives G (ty (out P) (Add n d) E u V).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I).
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp (and_left _ _ _ call)) as hq.
 pose proof (ArithmeticTypingOffsetOperations.offset_model _ Q hq) as om.
 pose proof (ArithmeticTypingOffsetHeads.typing_head _ Q n D k E (binary TPi A B) (sort c) u V hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ (and_left _ _ _ call))) ltac:(field (and_left _ _ _ h)) ltac:(field call) ltac:(field call)) as size.
 pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k d c V om ltac:(field call)) as eqc.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.PiNode _ _ _ _ k d A B u om ltac:(field call)) as values.
 pose proof (push 2 (offset_bound P) G _ hp) as hm;unfold raise in hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm;try rewrite !MW.core_ren in hm.
 pose proof (push 2 (offset_bound P) G _ h) as p;unfold raise in p;rewrite data_ren in p;try rewrite !MW.core_ren in p.
 pose proof (push 2 (offset_bound P) G _ (and_left _ _ _ call)) as wc;unfold raise in wc;rewrite MW.world_ren in wc;try rewrite !MW.core_ren in wc.
 pose proof (push 2 (offset_bound P) G _ eqc) as ec;unfold raise in ec;cbn [rename_formula] in ec;rewrite ArithmeticArgumentPruning.unary_rename in ec;try rewrite !MW.core_ren in ec.
 pose proof (push 2 (offset_bound P) G _ size) as wh;unfold raise,ArithmeticNormalizedProgram.query in wh;cbn [rename_formula] in wh;rewrite ArithmeticCallSyntax.invoke_rename in wh;try rewrite !MW.core_ren in wh.
 unfold ArithmeticOffsetShiftNodeView.result in values;eapply eliminate;[|exact values]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 match goal with |-derives (?hh::?gg) _=>pose proof (here gg hh) as view end.
 eapply (ArithmeticTypingOffsetLeaves.values_transport _ _ _ _ _ _ _ (binary TPi (Var 1) (Var 0)) (sort (up 2 c)));[field view|apply under;exact ec|].
 eapply (product_values _ (MW.up0 2 P) (up 2 d) (up 2 I) (up 2 k) (up 2 E) (up 2 n) (up 2 D) (up 2 A) (up 2 B) (up 2 a) (up 2 av) (up 2 b) (up 2 bv) (up 2 q) (Var 1) (Var 0));
 [apply under;exact hm|apply under;exact wc|apply under;field p|apply under;field p|field view|field view|apply under;field p|apply under;field p|].
 eapply (ArithmeticTypingOffsetResults.bound _ (MW.up0 2 P) _ _ (up 2 u) (up 2 V));[field view|apply under;exact ec|apply under;exact wh].
Defined.
Definition product G P n D A B a av b bv c cv q (hp:derives G (valid P)) (h:derives G (data P n D A B a av b bv c cv q)):derives G (f P n D (binary TPi A B) (sort c)).
Proof. pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ hp) as hm;unfold raise in hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm;try rewrite !MW.core_ren in hm.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ h) as p;unfold raise in p;rewrite data_ren in p;try rewrite !MW.core_ren in p.
 apply MW.introduce;eapply (at_product _ (MW.up0 6 P));[apply under;exact hm|apply under;exact p|apply here].
Defined.
End ArithmeticFusedFutureModalProducts.
Print Assumptions ArithmeticFusedFutureModalProducts.product.
