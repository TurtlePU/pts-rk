(** A physically weakened original entry remains typed at an arbitrary inserted target inside its gap. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticTypingOffset ArithmeticAuxiliaryTypingConstructors ArithmeticOffsetContextInvariant ArithmeticOffsetLookupSyntax ArithmeticOffsetSubstitutionSetup ArithmeticIndexOffset ArithmeticIndexOffsetBinder ArithmeticModelCarrier ArithmeticOffsetSubstitutionCarrier ArithmeticAdditionOrder ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftIndexSyntax ArithmeticTreeCodes ArithmeticFixedOriginInterpretation ArithmeticFixedOriginOperations ArithmeticFixedOriginSyntax ArithmeticTypedOffsetPrefix ArithmeticOffsetContextConstructors ArithmeticFusedFutureMixedComposition ArithmeticFusedFutureMixedPrefix ArithmeticTypingOffsetTypeScope ArithmeticAdditionAssociativity ArithmeticTypedOffsetPrefix.
Module ArithmeticFusedFutureInsertionFixed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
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

Local Abbreviation at_d:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation src P:=(ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P)).
Local Abbreviation orig:=ArithmeticFixedOriginSyntax.entry.
Local Abbreviation digit:=ArithmeticFusedFutureMixedPrefix.middle.
Local Abbreviation enclosed P D Y:=(ArithmeticOffsetContextData.enclosed (contexts P) D Y).
Local Abbreviation root_g P n D Y d I:=(ArithmeticOffsetContextData.insertion I (Succ (context_bound P)) n D Zero Y).
Definition data P n D d X e I k Y:=And (valid P) (And (ctx P n D) (And (ctx P (Add n d) X) (And (digit P D X d)
 (And (Le (Add d e) (amount P)) (And (Le k d) (And (w P e I (Add n d) X k Y) (enclosed P D Y))))))).
Lemma data_ren P n D d X e I k Y g:rename_formula g (data P n D d X e I k Y)=data (rename_parameters g P) (tr g n) (tr g D) (tr g d) (tr g X) (tr g e) (tr g I) (tr g k) (tr g Y).
Proof. unfold data,digit;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!fact_rename,ArithmeticOffsetLookupSyntax.mapped_rename,ArithmeticFusedFutureInsertions.world_ren,ArithmeticOffsetContextData.enclosed_rename,contexts_rename;reflexivity. Qed.
Definition term_image G P n d e k t x y (hp:derives G (valid P)) (sc0:derives G (ArithmeticTypingOffsetOrigin.type_scope P n t))
 (kd:derives G (Le k d)) (fit:derives G (Le (Add d e) (amount P))) (fst:derives G (sh P Zero d t x)) (snd:derives G (sh P k e x y)):derives G (sh P Zero (Add d e) t y).
Proof. eapply (ArithmeticFusedFutureMixedComposition.compose _ (substitutions P) n Zero k d e t x y);[|exact snd].
 unfold ArithmeticFusedFutureMixedComposition.data;apply and_intro;[exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ hp)|].
 apply and_intro;[exact sc0|apply and_intro;[apply zero|apply and_intro;[apply zero|apply and_intro]]].
 - eapply right_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|exact kd].
 - apply and_intro;[eapply transitive;[exact fit|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ hp)]|exact fst].
Defined.
Definition change_entry G P n D d e k u V y B (hp:derives G (valid P)) (kd:derives G (Le k d)) (fit:derives G (Le (Add d e) (amount P)))
 (old:derives G (orig P n D d u V)) (uu:derives G (sh P k e u y)) (vv:derives G (sh P k e V B)):derives G (orig P n D (Add d e) y B).
Proof. pose (W:=src_bound P).
 pose proof (push 2 W G _ hp) as hm;unfold raise in hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm.
 pose proof (push 2 W G _ kd) as kb. pose proof (push 2 W G _ fit) as f0.
 pose proof (push 2 W G _ uu) as a;unfold raise in a;rewrite ArithmeticTypingOffsetOrigin.offset_rename in a.
 pose proof (push 2 W G _ vv) as b;unfold raise in b;rewrite ArithmeticTypingOffsetOrigin.offset_rename in b.
 eapply (eliminate 2 W);[|exact old]. unfold raise;rewrite ArithmeticFixedOriginSyntax.entry_rename.
 match goal with |-derives (?h::?q) _=>pose proof (here q h) as o end.
 eapply (ArithmeticFixedOriginSyntax.introduce _ (up_parameters 2 P) _ _ _ _ _ (Var 1) (Var 0));apply and_intro;[field o|apply and_intro].
 - eapply (term_image _ (up_parameters 2 P) (up 2 n) (up 2 d) (up 2 e) (up 2 k) (Var 1) (up 2 u));[apply under;exact hm|eapply ArithmeticFixedOriginOperations.subject_scope;[apply under;exact hm|field o]|apply under;exact kb|apply under;exact f0|field o|apply under;exact a].
 - eapply (term_image _ (up_parameters 2 P) (up 2 n) (up 2 d) (up 2 e) (up 2 k) (Var 0) (up 2 V));[apply under;exact hm|eapply ArithmeticTypingOffsetTypeScope.derive;[apply under;exact hm|field o]|apply under;exact kb|apply under;exact f0|field o|apply under;exact b].
Defined.
Definition root G P n D d X e I k Y J (h:derives G (data P n D d X e I k Y)) (select:derives G (valid (at_d P (Add d e) J))):
 derives G (root_g P n D Y (Add d e) J).
Proof. pose proof (and_left _ _ _ h) as hp;assert (wd:derives G (w P e I (Add n d) X k Y)) by (field h).
 pose (Q:=at_d P e I);pose (R:=at_d P (Add d e) J).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp wd) as hq.
 pose proof (ArithmeticOffsetContextInvariant.valid G (contexts Q) I (Add n d) X k Y (ArithmeticTypingOffsetSetup.insertion_model _ _ hq) (ArithmeticTypingOffsetSetup.context_conditions _ _ hq) ltac:(field wd)) as stored.
 eapply (ArithmeticOffsetContextConstructors.base _ (contexts R));[exact (ArithmeticTypingOffsetSetup.insertion_model _ _ select)|exact (ArithmeticTypingOffsetSetup.context_room _ _ select)|field h| | |field stored|field h].
 - eapply ArithmeticFactTransport.transport;[|field wd];split;[apply ArithmeticAdditionAssociativity.associative|split;[apply eq_reflexivity|exact tt]].
 - eapply (ArithmeticFusedFutureMixedPrefix.mapped _ P n D d X e Y k);unfold ArithmeticFusedFutureMixedPrefix.ready.
   repeat first [exact hp|field h|field stored|solve [eapply transitive;[field h|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ hp)]]|apply and_intro].
Defined.
Definition typed G P n D d X e I k Y u V y B (h:derives G (data P n D d X e I k Y))
 (old:derives G (orig P n D d u V)) (uu:derives G (sh P k e u y)) (vv:derives G (sh P k e V B)):derives G (ty (out P) (Add (Add n d) e) Y y B).
Proof. pose proof (change_entry G P n D d e k u V y B ltac:(field h) ltac:(field h) ltac:(field h) old uu vv) as en.
 pose proof (renaming _ _ Datatypes.S h) as z;rewrite data_ren in z.
 pose proof (renaming _ _ Datatypes.S en) as ar;rewrite ArithmeticFixedOriginSyntax.entry_rename in ar.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct _ P (Add d e) ltac:(field h) ltac:(field h))|].
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 match goal with |-derives ?J _=>pose proof (and_right _ _ _ (here _ _):derives J (valid (at_d (rename_parameters Datatypes.S P) (Add (shift_term d) (shift_term e)) (Var 0)))) as added end.
 pose proof (root _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (shift_term d) (shift_term X) (shift_term e) (shift_term I) (shift_term k) (shift_term Y) (Var 0) (under _ _ _ z) added) as ins.
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (ArithmeticFixedOriginOperations.typed _ (rename_parameters Datatypes.S P) _ _ _ _ _ _ (Var 0) added ins (under _ _ _ ar)))].
 split;[apply symmetry,ArithmeticAdditionAssociativity.associative|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticFusedFutureInsertionFixed.
Print Assumptions ArithmeticFusedFutureInsertionFixed.typed.
