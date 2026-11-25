(** A normalized neutral application is typed in every inserted context. Hidden
    product and raw substitution images are obtained from actual finite offset tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertionProducts ArithmeticTypingOffsetCarrier ArithmeticOffsetScopedFunctionality ArithmeticTypingOffsetWitnesses ArithmeticTypingOffsetWitnessView ArithmeticFusedFutureModalApplications ArithmeticFusedFutureModalWorld.
Module ArithmeticFusedFutureInsertionApplications.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module General:=ArithmeticFusedFutureModalApplications.ArithmeticFusedFutureModalApplications.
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

Local Abbreviation app x y:=(binary TApp x y).
Local Abbreviation pi x y:=(binary TPi x y).
Local Abbreviation sc P n t:=(fact (scope_table P) (Succ (scope_bound P)) Scope [n;t]).
Local Abbreviation rr P n t c U:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;U]).
Local Abbreviation node q P k d a b r x y:=(ArithmeticOffsetShiftNodeView.point q (offset_table P) (Succ (offset_bound P)) k d a b r x y).
Definition data P n D F u A B C a av b bv q qu s qs:=And (ArithmeticFusedFutureInsertionProducts.domain P n D A a av q)
 (And (ArithmeticFusedFutureInsertionProducts.codomain P n D A B b bv) (And (f P n D F (pi A B)) (And (f P n D u A)
 (And (f P n D C (sort b)) (And (nf P n C) (And (read P n u qu) (And (rr P n s qs C)
 (And (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;u;B;s]) (And (sc P n (pi A B)) (sc P (Succ n) B)))))))))).
Lemma data_ren P n D F u A B C a av b bv q qu s qs r:rename_formula r (data P n D F u A B C a av b bv q qu s qs)=
 data (rename_parameters r P) (tr r n) (tr r D) (tr r F) (tr r u) (tr r A) (tr r B) (tr r C) (tr r a) (tr r av) (tr r b) (tr r bv) (tr r q) (tr r qu) (tr r s) (tr r qs).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticFusedFutureInsertionProducts.domain_ren,ArithmeticFusedFutureInsertionProducts.codomain_ren,!ArithmeticFusedFutureInsertions.all_ren,!fact_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition generic_data G P n D F u A B C a av b bv q qu s qs (v:derives G (data P n D F u A B C a av b bv q qu s qs)):derives G (General.data (plain P) n D F u A B C a av b bv q qu s qs).
Proof. apply and_intro;[eapply ArithmeticFusedFutureInsertionProducts.generic_domain;field v|eapply and_right;exact v]. Defined.
Definition values G P d I k E n D F u A B C a av b bv q qu s qs res V x y p i j r
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)) (pshift:derives G (sh P k d (pi A B) p)) (pview:derives G (node ArithmeticBinaryConstructors.PiNode P k d A B p i j)) (residual:derives G (sh P k d s r)):derives G (ty (out P) (Add n d) E res V).
Proof. eapply (General.values G (plain P) d I k E n D F u A B C a av b bv q qu s qs res V x y p i j r);first [eassumption|apply generic_data;exact h]. Defined.
Definition with_product G P d I k E n D F u A B C a av b bv q qu s qs res V x y p i j
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)) (pshift:derives G (sh P k d (pi A B) p)) (pview:derives G (node ArithmeticBinaryConstructors.PiNode P k d A B p i j)):derives G (ty (out P) (Add n d) E res V).
Proof. eapply (General.with_product G (plain P) d I k E n D F u A B C a av b bv q qu s qs res V x y p i j);first [eassumption|apply generic_data;exact h]. Defined.
Definition with_offset G P d I k E n D F u A B C a av b bv q qu s qs res V x y p
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)) (pshift:derives G (sh P k d (pi A B) p)):derives G (ty (out P) (Add n d) E res V).
Proof. eapply (General.with_offset G (plain P) d I k E n D F u A B C a av b bv q qu s qs res V x y p);first [eassumption|apply generic_data;exact h]. Defined.
Definition with_subject G P d I k E n D F u A B C a av b bv q qu s qs res V x y
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 (aview:derives G (node ArithmeticBinaryConstructors.AppNode P k d F u res x y)):derives G (ty (out P) (Add n d) E res V).
Proof. eapply (General.with_subject G (plain P) d I k E n D F u A B C a av b bv q qu s qs res V x y);first [eassumption|apply generic_data;exact h]. Defined.
Definition at_app G P d I k E n D F u A B C a av b bv q qu s qs res V
 (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs))
 (call:derives G (req P n D (app F u) C d I k E res V))
 :derives G (ty (out P) (Add n d) E res V).
Proof. eapply (General.at_app G (plain P) d I k E n D F u A B C a av b bv q qu s qs res V);first [eassumption|apply generic_data;exact h]. Defined.

Definition application G P n D F u A B C a av b bv q qu s qs (hp:derives G (valid P)) (h:derives G (data P n D F u A B C a av b bv q qu s qs)):
 derives G (f P n D (app F u) C).
Proof. eapply (General.application G (plain P) n D F u A B C a av b bv q qu s qs);first [eassumption|apply generic_data;exact h]. Defined.
End ArithmeticFusedFutureInsertionApplications.
Print Assumptions ArithmeticFusedFutureInsertionApplications.application.
