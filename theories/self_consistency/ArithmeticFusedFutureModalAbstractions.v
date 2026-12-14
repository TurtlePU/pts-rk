(** Both shifts of a computed lambda annotation agree in the same insertion model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureModalProducts ArithmeticTypingOffsetCarrier ArithmeticOffsetScopedFunctionality ArithmeticFusedFutureModalWorld.
Module ArithmeticFusedFutureModalAbstractions.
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
Definition data P n D A B t a av b bv q:=And (ArithmeticFusedFutureModalProducts.domain P n D A a av q)
 (And (ArithmeticFusedFutureModalProducts.codomain P n D A B b bv) (And (nf P (Succ n) B) (f P (Succ n) (ext D A) t B))).
Lemma data_ren P n D A B t a av b bv q r:rename_formula r (data P n D A B t a av b bv q)=data (MW.ren r P) (tr r n) (tr r D) (tr r A) (tr r B) (tr r t) (tr r a) (tr r av) (tr r b) (tr r bv) (tr r q).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticFusedFutureModalProducts.domain_ren,ArithmeticFusedFutureModalProducts.codomain_ren,fact_rename,MW.all_ren;cbn [rename_term map];rewrite ArithmeticBinaryConstructors.binary_rename;try rewrite !MW.core_ren;reflexivity. Qed.
Definition values G P d I k E n D A B t a av b bv q x u x' y res classifier (hp:derives G (valid P))
 (h:derives G (data P n D A B t a av b bv q)) (world:derives G (w P d I n D k E))
 (xa:derives G (sh P k d A x)) (xa':derives G (sh P k d A x')) (ut:derives G (sh P (Succ k) d t u)) (yb:derives G (sh P (Succ k) d B y))
 (er:derives G (Eq res (binary TLam x u))) (ec:derives G (Eq classifier (binary TPi x' y)))
 (paid:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [Add n d;E;res;classifier]) (out_aux_bound P))):
 derives G (ty (out P) (Add n d) E res classifier).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I).
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (and_left _ _ _ h) as da;pose proof (and_left _ _ _ (and_right _ _ _ h)) as db.
 pose proof (ArithmeticTypingOffsetTransport.cutoff G Q n D k E hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ world))) as hk.
 pose proof (ArithmeticFusedFutureModalProducts.domain_value G P d I k E n D A a av q x hp world da xa) as dx.
 pose proof (ArithmeticFusedFutureModalProducts.child G P d I k E n D A a av q x hp world da xa) as child.
 pose proof (ArithmeticFusedFutureModalProducts.body_value G P d I k E n D A B a av b bv q x y hp world da db xa yb) as cx.
 assert (uc:derives G (ty (out P) (Succ (Add n d)) (ext E x) u y)).
 { eapply ArithmeticFactTransport.transport;[|eapply (MW.use _ P (Succ n) (ext D A) t B d I (Succ k) (ext E x) u y)].
   - split;[apply ArithmeticSuccessorDeductions.left_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
   - field h.
   - unfold req;apply and_intro;[exact child|apply and_intro;assumption]. }
 assert (eqtype:derives G (Eq classifier (binary TPi x y))).
 { eapply transitivity;[exact ec|apply ArithmeticBinaryConstructors.binary_equal;[|apply eq_reflexivity]].
   eapply (ArithmeticOffsetScopedFunctionality.unique G (substitutions Q) n k d A x' x);
   [exact (ArithmeticTypingOffsetModels.substitution_conditions _ Q hq)|exact (ArithmeticTypingOffsetModels.amount_input_bound _ Q hq)|exact hk|
    exact (ArithmeticTypingOffsetModels.scope_input_fact _ Q Scope [n;A] hq (ArithmeticTypingOffsetCarrier.normal_subject _ Q n A hq ltac:(field da)))|exact xa'|exact xa]. }
 eapply (ArithmeticTypingOffsetLeaves.values_transport _ _ _ _ _ _ _ (binary TLam x u) (binary TPi x y));[exact er|exact eqtype|].
 eapply ArithmeticTypingOffsetReadbackConstructors.lambda;
 [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ Q hq)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q hq)|exact dx|
 exact (ArithmeticTypingOffsetTransport.readback_transport G Q n k A q A x x hq hk ltac:(field da) xa xa)|exact dx|exact cx|
 exact (ArithmeticTypingOffsetResults.next_normal _ Q n y (ArithmeticTypingOffsetHeads.normal_preserved _ Q (Succ n) (Succ k) B y hq (ArithmeticSuccessorDeductions.successor_monotone _ _ _ hk) ltac:(field h) yb))|exact uc|
 exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [a;av] hq ltac:(field da))|exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [b;bv] hq ltac:(field db))|
 exact (ArithmeticTypingOffsetResults.bound _ Q _ _ res classifier _ _ er eqtype paid)].
Defined.
Definition after_subject G P d I k E n D A B t a av b bv q res classifier x u (hp:derives G (valid P))
 (h:derives G (data P n D A B t a av b bv q)) (call:derives G (req P n D (binary TLam A t) (binary TPi A B) d I k E res classifier))
 (subject:derives G (ArithmeticOffsetShiftNodeView.point ArithmeticBinaryConstructors.LamNode (offset_table P) (Succ (offset_bound P)) k d A t res x u)):
 derives G (ty (out P) (Add n d) E res classifier).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I).
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp (and_left _ _ _ call)) as hq.
 pose proof (ArithmeticTypingOffsetOperations.offset_model _ Q hq) as om.
 pose proof (ArithmeticTypingOffsetHeads.typing_head _ Q n D k E (binary TLam A t) (binary TPi A B) res classifier hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ (and_left _ _ _ call))) ltac:(field (and_left _ _ _ h)) ltac:(field call) ltac:(field call)) as size.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.PiNode _ _ _ _ k d A B classifier om ltac:(field call)) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as hm;unfold raise in hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm;try rewrite !MW.core_ren in hm.
 pose proof (push 2 (offset_bound P) G _ h) as p;unfold raise in p;rewrite data_ren in p;try rewrite !MW.core_ren in p.
 pose proof (push 2 (offset_bound P) G _ (and_left _ _ _ call)) as wc;unfold raise in wc;rewrite MW.world_ren in wc;try rewrite !MW.core_ren in wc.
 pose proof (push 2 (offset_bound P) G _ subject) as uv;unfold raise in uv;rewrite ArithmeticOffsetShiftNodeView.point_rename in uv;try rewrite !MW.core_ren in uv.
 pose proof (push 2 (offset_bound P) G _ size) as wh;unfold raise,ArithmeticNormalizedProgram.query in wh;cbn [rename_formula] in wh;rewrite ArithmeticCallSyntax.invoke_rename in wh;try rewrite !MW.core_ren in wh.
 unfold ArithmeticOffsetShiftNodeView.result in obs;eapply eliminate;[|exact obs]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 match goal with |-derives (?hh::?gg) _=>pose proof (here gg hh) as cv end.
 eapply (values _ (MW.up0 2 P) (up 2 d) (up 2 I) (up 2 k) (up 2 E) (up 2 n) (up 2 D) (up 2 A) (up 2 B) (up 2 t) (up 2 a) (up 2 av) (up 2 b) (up 2 bv) (up 2 q) (up 2 x) (up 2 u) (Var 1) (Var 0));
 [apply under;exact hm|apply under;exact p|apply under;exact wc|apply under;field uv|field cv|apply under;field uv|field cv|apply under;field uv|field cv|apply under;exact wh].
Defined.
Definition at_lambda G P d I k E n D A B t a av b bv q res classifier (hp:derives G (valid P))
 (h:derives G (data P n D A B t a av b bv q)) (call:derives G (req P n D (binary TLam A t) (binary TPi A B) d I k E res classifier)):
 derives G (ty (out P) (Add n d) E res classifier).
Proof.
 pose proof (ArithmeticTypingOffsetOperations.offset_model _ P hp) as om.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.LamNode _ _ _ _ k d A t res om ltac:(field call)) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as hm;unfold raise in hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm;try rewrite !MW.core_ren in hm.
 pose proof (push 2 (offset_bound P) G _ h) as p;unfold raise in p;rewrite data_ren in p;try rewrite !MW.core_ren in p.
 pose proof (push 2 (offset_bound P) G _ call) as wc;unfold raise in wc;rewrite MW.possible_ren,!ArithmeticBinaryConstructors.binary_rename in wc;try rewrite !MW.core_ren in wc.
 unfold ArithmeticOffsetShiftNodeView.result in obs;eapply eliminate;[|exact obs]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (after_subject _ (MW.up0 2 P) (up 2 d) (up 2 I) (up 2 k) (up 2 E) (up 2 n) (up 2 D) (up 2 A) (up 2 B) (up 2 t) (up 2 a) (up 2 av) (up 2 b) (up 2 bv) (up 2 q) (up 2 res) (up 2 classifier) (Var 1) (Var 0));
 [apply under;exact hm|apply under;exact p|apply under;exact wc|apply here].
Defined.
Definition abstraction G P n D A B t a av b bv q (hp:derives G (valid P)) (h:derives G (data P n D A B t a av b bv q)):derives G (f P n D (binary TLam A t) (binary TPi A B)).
Proof. pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ hp) as hm;unfold raise in hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm;try rewrite !MW.core_ren in hm.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ h) as p;unfold raise in p;rewrite data_ren in p;try rewrite !MW.core_ren in p.
 apply MW.introduce;eapply (at_lambda _ (MW.up0 6 P));[apply under;exact hm|apply under;exact p|apply here].
Defined.
End ArithmeticFusedFutureModalAbstractions.
Print Assumptions ArithmeticFusedFutureModalAbstractions.abstraction.
