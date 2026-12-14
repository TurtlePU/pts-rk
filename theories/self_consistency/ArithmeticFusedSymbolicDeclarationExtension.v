(** The bounded lookup map extends across an actual retained binder.
    A successor lookup first exposes the physical predecessor classifier
    in the source checker, which selects its certificate in the old map. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticLookupCases ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionCarrier ArithmeticModelCarrier ArithmeticSelectedDeclarationTransport ArithmeticTypedSourceTransfer ArithmeticSelectedVariableClassifier ArithmeticSortedLookupExtension
 ArithmeticFusedSymbolicDeclarationOrigin ArithmeticFusedSymbolicDeclarationStep ArithmeticFusedSymbolicDeclarationPackage ArithmeticFusedSymbolicDeclarationMap ArithmeticBinaryConstructors ArithmeticFactTransport.
Module ArithmeticFusedSymbolicDeclarationExtension.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation mapped:=ArithmeticFusedSymbolicDeclarationMap.mapped. Local Abbreviation pkg:=ArithmeticFusedSymbolicDeclarationPackage.package.
Local Abbreviation basis:=ArithmeticFusedSymbolicDeclarationOrigin.basis. Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope. Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation code F t:=(fact(O.out_original F)(Succ(O.out_bound F))Code[t]).
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition frame Q F (p:nat->term)C E y:=And (ArithmeticTypingOffsetSetup.conditions F)(And (inc Q(src F))(And (basis F p)
 (And (Le (Succ(p 0))(O.amount F))(And (Le(xt E(p 6))(O.context_bound F))(And(code F E)(And(code F(p 6))
 (And (sh F Zero(p 2)y)(mapped Q F(p 0)(p 1)(p 2)C E)))))))).
Lemma frame_ren Q F p C E y f:rename_formula f(frame Q F p C E y)=frame(rename_parameters f Q)(O.rename_parameters f F)(ren f p)(rn f C)(rn f E)(rn f y).
Proof. unfold frame;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypedSourceTransfer.includes_rename,ArithmeticFusedSymbolicDeclarationOrigin.basis_ren,
 ArithmeticBinaryConstructors.binary_rename,!fact_rename,ArithmeticTypingOffsetOrigin.shifted_rename,ArithmeticFusedSymbolicDeclarationMap.mapped_ren;reflexivity. Qed.
Definition raw_shift G Q F a b (m:derives G(ArithmeticTypingOffsetSetup.conditions F))(i:derives G(inc Q(src F)))(s:derives G(raw Q Shift[Zero;a;b])):derives G(sh F Zero a b).
Proof.
 pose (ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ m).
 eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound _ _ m)|exact (ArithmeticOffsetSubstitutionCarrier.source_to_raw _ _ ms)]|
 exact (ArithmeticTypingOffsetSetup.source_original _ _ m)|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)|exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ i s)].
Qed.
Definition first G Q F p C E y T (ready:derives G(frame Q F p C E y))(lk:derives G(raw Q Lookup[xt C(p 3);Zero;T])):
 derives G(pkg F(Succ(p 0))(Succ(p 1))y T(xt E(p 6))Zero).
Proof.
 pose (ms:=and_left _ _ _ ready). pose (i:=and_left _ _ _ (and_right _ _ _ ready)).
 eapply ArithmeticFusedSymbolicDeclarationStep.fresh;[exact ms|field ready|field ready|field ready|field ready| |field ready].
 eapply (raw_shift G Q F);[exact ms|exact i|eapply ArithmeticSelectedVariableClassifier.zero_shift;[exact (and_left _ _ _ (and_left _ _ _ i))|exact lk]].
Qed.
Definition previous G Q C a i T X (m:derives G(model(syntax_bound Q)(syntax_table Q)(Succ(syntax_bound Q))))
 (lk:derives G(raw Q Lookup[xt C a;Succ i;T]))
 (go:forall J f t,mv G J f->derives J(raw(rename_parameters f Q)Lookup[rn f C;rn f i;t])->derives J(raw(rename_parameters f Q)Shift[Zero;t;rn f T])->derives J(rename_formula f X)):derives G X.
Proof. pose (B:=syntax_bound Q);pose(R:=syntax_table Q);pose(xs:=[xt C a;Succ i;T]).
 eapply ArithmeticHornCases.checker;[|exact m|exact (and_left _ _ _ lk)|exact (and_right _ _ _ lk)].
 change (ArithmeticHornCases.branches [lookup_zero;lookup_successor] G B R(Succ B)(invoke Lookup xs)X).
 split;[apply ArithmeticLookupCases.zero_rejects_successor|split;[|exact tt]];unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise;pose(f:=fun j=>5+j).
 match goal with |-derives (?F::?H)_=>pose(J:=F::H);pose(mv0:=ArithmeticSourceModelWitnesses.under_block 5 G B F);pose(mx:=here H F) end.
 pose (detail:=ArithmeticLookupCases.details J true R(Succ B)C a(Succ i)T mx). pose (idx:=imp_elim _ _ _ (arithmetic J _ (successor_injective _ _))(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ detail)))).
 pose (ctx:=and_left _ _ _ detail). pose (out0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ detail))).
 eapply (go J f (Var 3) mv0);eapply ArithmeticFactTransport.transport;[|exact (ArithmeticLookupCases.lookup_premise J R(Succ B)(invoke Lookup xs)mx)| |exact (ArithmeticLookupCases.shift_premise J true R(Succ B)(invoke Lookup xs)mx)];eqs.
Qed.
Definition later G Q F p C E y i T (ready:derives G(frame Q F p C E y))(below:derives G(Le(Succ i)(p 1)))(lk:derives G(raw Q Lookup[xt C(p 3);Succ i;T])):
 derives G(pkg F(Succ(p 0))(Succ(p 1))y T(xt E(p 6))(Succ i)).
Proof.
 pose (incl:=and_left _ _ _ (and_right _ _ _ ready)). pose(m:=and_left _ _ _ ready).
 pose (ix:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[xt C(p 3);Succ i;T]1 lk)).
 pose (ib:=transitive _ _ _ _ ix (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ incl)))(ArithmeticTypingOffsetModels.source_scope_bound _ _ m))).
 eapply (previous G Q C(p 3)i T);[exact (and_left _ _ _ (and_left _ _ _ incl))|exact lk|].
 intros J f t move pre step;rewrite ArithmeticFusedSymbolicDeclarationPackage.package_ren;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(move _ ready) as fr;rewrite frame_ren in fr. pose(P:=rename_parameters f Q). pose(V:=O.rename_parameters f F). pose(v:=ren f p).
 eapply (ArithmeticFusedSymbolicDeclarationStep.older J V(v 0)(v 1)(v 2)t(rn f y)(rn f T)(rn f E)(v 6)(rn f i));
 [field fr|field fr|field fr|exact (move _ ib)| |field fr| |field fr].
 - eapply (ArithmeticFusedSymbolicDeclarationMap.at_index J P V (v 0)(v 1)(v 2)(rn f C)(rn f E)(rn f i)t);[field fr|exact (move _ below)|exact pre].
 - eapply raw_shift;[field fr|field fr|exact step].
Qed.
Definition branch G Q F p C E y i T (ready:derives G(frame Q F p C E y))(cut:derives G(Le(Succ i)(Succ(p 1))))(lk:derives G(raw Q Lookup[xt C(p 3);i;T])):
 derives G(pkg F(Succ(p 0))(Succ(p 1))y T(xt E(p 6))i).
Proof.
 eapply (ArithmeticSortedLookupExtension.split_index G i);[intros J f m e|intros J f z m e].
 all: rewrite ArithmeticFusedSymbolicDeclarationPackage.package_ren;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;
 pose proof (m _ ready) as fr;rewrite frame_ren in fr;pose proof(m _ lk)as ll;rewrite fact_rename in ll;cbn [map] in ll;rewrite ArithmeticBinaryConstructors.binary_rename in ll;
 eapply ArithmeticFusedSymbolicDeclarationMap.change_index;[exact (and_left _ _ _ fr)|apply symmetry;exact e|].
 - eapply (first J (rename_parameters f Q)(O.rename_parameters f F)(ren f p));[exact fr|eapply ArithmeticFactTransport.transport;[|exact ll];eqs].
 - eapply (later J (rename_parameters f Q)(O.rename_parameters f F)(ren f p));[exact fr| |eapply ArithmeticFactTransport.transport;[|exact ll];eqs].
   eapply ArithmeticDiscreteOrder.reflects;eapply left_equality;[apply successor;exact e|exact (m _ cut)].
Qed.
Definition extension G Q F p C E y (ready:derives G(frame Q F p C E y)):derives G(mapped Q F(Succ(p 0))(Succ(p 1))y(xt C(p 3))(xt E(p 6))).
Proof. apply ArithmeticFusedSymbolicDeclarationMap.introduce;intros J f i T move cut lk.
 pose proof(move _ ready) as rr;rewrite frame_ren in rr. rewrite ArithmeticBinaryConstructors.binary_rename in lk|-*.
 eapply (branch J (rename_parameters f Q)(O.rename_parameters f F)(ren f p));[exact rr|exact cut|exact lk].
Qed.
End ArithmeticFusedSymbolicDeclarationExtension.
Print Assumptions ArithmeticFusedSymbolicDeclarationExtension.extension.
