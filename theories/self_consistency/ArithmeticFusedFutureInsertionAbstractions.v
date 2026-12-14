(** Both shifts of a computed lambda annotation agree in the same insertion model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertionProducts ArithmeticTypingOffsetCarrier ArithmeticOffsetScopedFunctionality ArithmeticFusedFutureModalAbstractions ArithmeticFusedFutureModalWorld.
Module ArithmeticFusedFutureInsertionAbstractions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module General:=ArithmeticFusedFutureModalAbstractions.ArithmeticFusedFutureModalAbstractions.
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
Definition data P n D A B t a av b bv q:=And (ArithmeticFusedFutureInsertionProducts.domain P n D A a av q)
 (And (ArithmeticFusedFutureInsertionProducts.codomain P n D A B b bv) (And (nf P (Succ n) B) (f P (Succ n) (ext D A) t B))).
Lemma data_ren P n D A B t a av b bv q r:rename_formula r (data P n D A B t a av b bv q)=data (rename_parameters r P) (tr r n) (tr r D) (tr r A) (tr r B) (tr r t) (tr r a) (tr r av) (tr r b) (tr r bv) (tr r q).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticFusedFutureInsertionProducts.domain_ren,ArithmeticFusedFutureInsertionProducts.codomain_ren,fact_rename,ArithmeticFusedFutureInsertions.all_ren;cbn [rename_term map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition generic_data G P n D A B t a av b bv q (v:derives G (data P n D A B t a av b bv q)):derives G (General.data (plain P) n D A B t a av b bv q).
Proof. apply and_intro;[eapply ArithmeticFusedFutureInsertionProducts.generic_domain;field v|eapply and_right;exact v]. Defined.
Definition values G P d I k E n D A B t a av b bv q x u x' y res classifier (hp:derives G (valid P))
 (h:derives G (data P n D A B t a av b bv q)) (world:derives G (w P d I n D k E))
 (xa:derives G (sh P k d A x)) (xa':derives G (sh P k d A x')) (ut:derives G (sh P (Succ k) d t u)) (yb:derives G (sh P (Succ k) d B y))
 (er:derives G (Eq res (binary TLam x u))) (ec:derives G (Eq classifier (binary TPi x' y)))
 (paid:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [Add n d;E;res;classifier]) (out_aux_bound P))):
 derives G (ty (out P) (Add n d) E res classifier).
Proof. eapply (General.values G (plain P) d I k E n D A B t a av b bv q x u x' y res classifier);first [eassumption|apply generic_data;exact h]. Defined.
Definition after_subject G P d I k E n D A B t a av b bv q res classifier x u (hp:derives G (valid P))
 (h:derives G (data P n D A B t a av b bv q)) (call:derives G (req P n D (binary TLam A t) (binary TPi A B) d I k E res classifier))
 (subject:derives G (ArithmeticOffsetShiftNodeView.point ArithmeticBinaryConstructors.LamNode (offset_table P) (Succ (offset_bound P)) k d A t res x u)):
 derives G (ty (out P) (Add n d) E res classifier).
Proof. eapply (General.after_subject G (plain P) d I k E n D A B t a av b bv q res classifier x u);first [eassumption|apply generic_data;exact h]. Defined.
Definition at_lambda G P d I k E n D A B t a av b bv q res classifier (hp:derives G (valid P))
 (h:derives G (data P n D A B t a av b bv q)) (call:derives G (req P n D (binary TLam A t) (binary TPi A B) d I k E res classifier)):
 derives G (ty (out P) (Add n d) E res classifier).
Proof. eapply (General.at_lambda G (plain P) d I k E n D A B t a av b bv q res classifier);first [eassumption|apply generic_data;exact h]. Defined.
Definition abstraction G P n D A B t a av b bv q (hp:derives G (valid P)) (h:derives G (data P n D A B t a av b bv q)):derives G (f P n D (binary TLam A t) (binary TPi A B)).
Proof. eapply (General.abstraction G (plain P) n D A B t a av b bv q);first [eassumption|apply generic_data;exact h]. Defined.
End ArithmeticFusedFutureInsertionAbstractions.
Print Assumptions ArithmeticFusedFutureInsertionAbstractions.abstraction.
