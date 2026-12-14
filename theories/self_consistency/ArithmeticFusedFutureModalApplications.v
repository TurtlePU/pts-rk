(** A normalized neutral application is typed in every inserted context. Hidden
    product and raw substitution images are obtained from actual finite offset tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureModalProducts ArithmeticTypingOffsetCarrier ArithmeticOffsetScopedFunctionality ArithmeticTypingOffsetWitnesses ArithmeticTypingOffsetWitnessView ArithmeticFusedFutureModalWorld.
Module ArithmeticFusedFutureModalApplications.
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

Local Abbreviation app x y:=(binary TApp x y).
Local Abbreviation pi x y:=(binary TPi x y).
Local Abbreviation sc P n t:=(fact (scope_table P) (Succ (scope_bound P)) Scope [n;t]).
Local Abbreviation rr P n t c U:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;U]).
Local Abbreviation node q P k d a b r x y:=(ArithmeticOffsetShiftNodeView.point q (offset_table P) (Succ (offset_bound P)) k d a b r x y).
Definition data P n D F u A B C a av b bv q qu s qs:=And (ArithmeticFusedFutureModalProducts.domain P n D A a av q)
 (And (ArithmeticFusedFutureModalProducts.codomain P n D A B b bv) (And (f P n D F (pi A B)) (And (f P n D u A)
 (And (f P n D C (sort b)) (And (nf P n C) (And (read P n u qu) (And (rr P n s qs C)
 (And (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;u;B;s]) (And (sc P n (pi A B)) (sc P (Succ n) B)))))))))).
Lemma data_ren P n D F u A B C a av b bv q qu s qs r:rename_formula r (data P n D F u A B C a av b bv q qu s qs)=
 data (MW.ren r P) (tr r n) (tr r D) (tr r F) (tr r u) (tr r A) (tr r B) (tr r C) (tr r a) (tr r av) (tr r b) (tr r bv) (tr r q) (tr r qu) (tr r s) (tr r qs).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticFusedFutureModalProducts.domain_ren,ArithmeticFusedFutureModalProducts.codomain_ren,!MW.all_ren,!fact_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;try rewrite !MW.core_ren;reflexivity. Qed.
Definition values G P d I k E n D F u A B C a av b bv q qu s qs res V x y p i j r
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)) (pshift:derives G (sh P k d (pi A B) p)) (pview:derives G (node ArithmeticBinaryConstructors.PiNode P k d A B p i j)) (residual:derives G (sh P k d s r)):derives G (ty (out P) (Add n d) E res V).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I). pose proof (and_left _ _ _ call) as world.
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (ArithmeticTypingOffsetTransport.cutoff G Q n D k E hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ world))) as hk.

 pose proof (and_left _ _ _ h) as da;pose proof (and_left _ _ _ (and_right _ _ _ h)) as db.
 pose proof (ArithmeticFusedFutureModalProducts.domain_value G P d I k E n D A a av q i hp world da ltac:(field pview)) as dom.
 pose proof (ArithmeticFusedFutureModalProducts.body_value G P d I k E n D A B a av b bv q i j hp world da db ltac:(field pview) ltac:(field pview)) as cod.
 assert (tf:derives G (ty (out P) (Add n d) E x (pi i j))).
 { eapply (ArithmeticTypingOffsetLeaves.values_transport _ _ _ _ _ _ _ x p);[apply eq_reflexivity|apply symmetry;field pview|].
   eapply (MW.use _ P n D F (pi A B) d I k E x p);[field h|unfold req;apply and_intro;[exact world|apply and_intro;[field aview|exact pshift]]]. }
 assert (tu:derives G (ty (out P) (Add n d) E y i)).
 { eapply (MW.use _ P n D u A d I k E y i);[field h|unfold req;apply and_intro;[exact world|apply and_intro;[field aview|field pview]]]. }
 assert (tc:derives G (ty (out P) (Add n d) E V (sort b))).
 { eapply (MW.use _ P n D C (sort b) d I k E V (sort b));[field h|unfold req;apply and_intro;[exact world|apply and_intro;[field call|]]].
   eapply (MW.grade_shift _ P d I n D k E b bv);[exact hp|exact world|field da|field db|field db]. }
 pose proof (ArithmeticTypingOffsetHeads.typing_head _ Q n D k E (app F u) C res V hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ world)) ltac:(field da) ltac:(field call) ltac:(field call)) as size.
 pose proof (ArithmeticTypingOffsetOperations.application_substitution G Q n k u B s y j r hq hk ltac:(field h)
 (ArithmeticTypingOffsetCarrier.readback_scope G false Q n u qu u hq ltac:(field h))
 (ArithmeticTypingOffsetCarrier.readback_scope G false Q n s qs C hq ltac:(field h)) ltac:(field h) ltac:(field aview) ltac:(field pview) residual) as sub0.
 eapply (ArithmeticTypingOffsetLeaves.values_transport _ _ _ _ _ _ _ (app x y) V);[field aview|apply eq_reflexivity|].
 eapply ArithmeticTypingOffsetReadbackConstructors.application;[exact (ArithmeticTypingOffsetSetup.target_auxiliary _ Q hq)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q hq)|
 exact tf|exact tu|exact tu|exact dom|exact cod|exact tc|exact (ArithmeticTypingOffsetHeads.normal_preserved G Q n k C V hq hk ltac:(field h) ltac:(field call))|
 exact (ArithmeticTypingOffsetTransport.readback_transport G Q n k u qu u y y hq hk ltac:(field h) ltac:(field aview) ltac:(field aview))|
 exact (ArithmeticTypingOffsetTransport.readback_transport G Q n k s qs C r V hq hk ltac:(field h) residual ltac:(field call))|
 exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [a;av] hq ltac:(field da))|exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [b;bv] hq ltac:(field db))|exact sub0|
 exact (ArithmeticTypingOffsetResults.bound _ Q _ _ res V _ V ltac:(field aview) (eq_reflexivity _ _) size)].
Defined.
Definition with_product G P d I k E n D F u A B C a av b bv q qu s qs res V x y p i j
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)) (pshift:derives G (sh P k d (pi A B) p)) (pview:derives G (node ArithmeticBinaryConstructors.PiNode P k d A B p i j)):derives G (ty (out P) (Add n d) E res V).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I). pose proof (and_left _ _ _ call) as world.
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (ArithmeticTypingOffsetTransport.cutoff G Q n D k E hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ world))) as hk.
 pose proof (ArithmeticTypingOffsetWitnessView.project G _ _ d n k s (ArithmeticTypingOffsetWitnesses.readback_witness G false Q n k s qs C hq hk ltac:(field h))) as obs.
 pose proof (push 1 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in zhp;try rewrite !MW.core_ren in zhp.
 pose proof (push 1 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite data_ren in zh;try rewrite !MW.core_ren in zh.
 pose proof (push 1 (offset_bound P) G _ call) as zcall;unfold raise in zcall;rewrite MW.possible_ren,!ArithmeticBinaryConstructors.binary_rename in zcall;try rewrite !MW.core_ren in zcall.
 pose proof (push 1 (offset_bound P) G _ aview) as zaview;unfold raise in zaview;rewrite ArithmeticOffsetShiftNodeView.point_rename in zaview;try rewrite !MW.core_ren in zaview.
 pose proof (push 1 (offset_bound P) G _ pshift) as zpshift;unfold raise in zpshift;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in zpshift;try rewrite !MW.core_ren in zpshift.
 pose proof (push 1 (offset_bound P) G _ pview) as zpview;unfold raise in zpview;rewrite ArithmeticOffsetShiftNodeView.point_rename in zpview;try rewrite !MW.core_ren in zpview.
 unfold ArithmeticTypingOffsetWitnessView.view in obs;eapply eliminate;[|exact obs]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (values _ (MW.up0 1 P) (up 1 d) (up 1 I) (up 1 k) (up 1 E) (up 1 n) (up 1 D) (up 1 F) (up 1 u) (up 1 A) (up 1 B) (up 1 C) (up 1 a) (up 1 av) (up 1 b) (up 1 bv) (up 1 q) (up 1 qu) (up 1 s) (up 1 qs) (up 1 res) (up 1 V) (up 1 x) (up 1 y) (up 1 p) (up 1 i) (up 1 j) (Var 0));
 [apply under;exact zhp|apply under;exact zh|apply under;exact zcall|apply under;exact zaview|apply under;exact zpshift|apply under;exact zpview|apply here].
Defined.
Definition with_offset G P d I k E n D F u A B C a av b bv q qu s qs res V x y p
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)) (pshift:derives G (sh P k d (pi A B) p)):derives G (ty (out P) (Add n d) E res V).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I). pose proof (and_left _ _ _ call) as world.
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (ArithmeticTypingOffsetTransport.cutoff G Q n D k E hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ world))) as hk.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.PiNode _ _ _ _ k d A B p (ArithmeticTypingOffsetOperations.offset_model _ Q hq) pshift) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in zhp;try rewrite !MW.core_ren in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite data_ren in zh;try rewrite !MW.core_ren in zh.
 pose proof (push 2 (offset_bound P) G _ call) as zcall;unfold raise in zcall;rewrite MW.possible_ren,!ArithmeticBinaryConstructors.binary_rename in zcall;try rewrite !MW.core_ren in zcall.
 pose proof (push 2 (offset_bound P) G _ aview) as zaview;unfold raise in zaview;rewrite ArithmeticOffsetShiftNodeView.point_rename in zaview;try rewrite !MW.core_ren in zaview.
 pose proof (push 2 (offset_bound P) G _ pshift) as zpshift;unfold raise in zpshift;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in zpshift;try rewrite !MW.core_ren in zpshift.
 unfold ArithmeticOffsetShiftNodeView.result in obs;eapply eliminate;[|exact obs]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (with_product _ (MW.up0 2 P) (up 2 d) (up 2 I) (up 2 k) (up 2 E) (up 2 n) (up 2 D) (up 2 F) (up 2 u) (up 2 A) (up 2 B) (up 2 C) (up 2 a) (up 2 av) (up 2 b) (up 2 bv) (up 2 q) (up 2 qu) (up 2 s) (up 2 qs) (up 2 res) (up 2 V) (up 2 x) (up 2 y) (up 2 p) (Var 1) (Var 0));
 [apply under;exact zhp|apply under;exact zh|apply under;exact zcall|apply under;exact zaview|apply under;exact zpshift|apply here].
Defined.
Definition with_subject G P d I k E n D F u A B C a av b bv q qu s qs res V x y
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)):derives G (ty (out P) (Add n d) E res V).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I). pose proof (and_left _ _ _ call) as world.
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (ArithmeticTypingOffsetTransport.cutoff G Q n D k E hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ world))) as hk.
 pose proof (ArithmeticTypingOffsetWitnessView.project G _ _ d n k (pi A B) (ArithmeticTypingOffsetCarrier.scoped_offset G Q n k (pi A B) hq hk ltac:(field h))) as obs.
 pose proof (push 1 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in zhp;try rewrite !MW.core_ren in zhp.
 pose proof (push 1 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite data_ren in zh;try rewrite !MW.core_ren in zh.
 pose proof (push 1 (offset_bound P) G _ call) as zcall;unfold raise in zcall;rewrite MW.possible_ren,!ArithmeticBinaryConstructors.binary_rename in zcall;try rewrite !MW.core_ren in zcall.
 pose proof (push 1 (offset_bound P) G _ aview) as zaview;unfold raise in zaview;rewrite ArithmeticOffsetShiftNodeView.point_rename in zaview;try rewrite !MW.core_ren in zaview.
 unfold ArithmeticTypingOffsetWitnessView.view in obs;eapply eliminate;[|exact obs]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (with_offset _ (MW.up0 1 P) (up 1 d) (up 1 I) (up 1 k) (up 1 E) (up 1 n) (up 1 D) (up 1 F) (up 1 u) (up 1 A) (up 1 B) (up 1 C) (up 1 a) (up 1 av) (up 1 b) (up 1 bv) (up 1 q) (up 1 qu) (up 1 s) (up 1 qs) (up 1 res) (up 1 V) (up 1 x) (up 1 y) (Var 0));
 [apply under;exact zhp|apply under;exact zh|apply under;exact zcall|apply under;exact zaview|match goal with |-derives (?H0::?Γ) _=>pose proof (here Γ H0) as input end;unfold up in input;rewrite ArithmeticBinaryConstructors.binary_rename in input;exact input].
Defined.
Definition at_app G P d I k E n D F u A B C a av b bv q qu s qs res V
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 :derives G (ty (out P) (Add n d) E res V).
Proof.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I). pose proof (and_left _ _ _ call) as world.
 pose proof (MW.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (ArithmeticTypingOffsetTransport.cutoff G Q n D k E hq ltac:(field (MW.plain _ _ _ _ _ _ _ _ world))) as hk.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.AppNode _ _ _ _ k d F u res (ArithmeticTypingOffsetOperations.offset_model G Q hq) ltac:(field call)) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in zhp;try rewrite !MW.core_ren in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite data_ren in zh;try rewrite !MW.core_ren in zh.
 pose proof (push 2 (offset_bound P) G _ call) as zcall;unfold raise in zcall;rewrite MW.possible_ren,!ArithmeticBinaryConstructors.binary_rename in zcall;try rewrite !MW.core_ren in zcall.
 unfold ArithmeticOffsetShiftNodeView.result in obs;eapply eliminate;[|exact obs]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (with_subject _ (MW.up0 2 P) (up 2 d) (up 2 I) (up 2 k) (up 2 E) (up 2 n) (up 2 D) (up 2 F) (up 2 u) (up 2 A) (up 2 B) (up 2 C) (up 2 a) (up 2 av) (up 2 b) (up 2 bv) (up 2 q) (up 2 qu) (up 2 s) (up 2 qs) (up 2 res) (up 2 V) (Var 1) (Var 0));
 [apply under;exact zhp|apply under;exact zh|apply under;exact zcall|apply here].
Defined.

Definition application G P n D F u A B C a av b bv q qu s qs (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs)):
 derives G (f P n D (app F u) C).
Proof. pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ hp) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m;try rewrite !MW.core_ren in m.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ h) as p;unfold raise in p;rewrite data_ren in p;try rewrite !MW.core_ren in p.
 apply MW.introduce;eapply (at_app _ (MW.up0 6 P));[apply under;exact m|apply under;exact p|apply here].
Defined.
End ArithmeticFusedFutureModalApplications.
Print Assumptions ArithmeticFusedFutureModalApplications.application.
