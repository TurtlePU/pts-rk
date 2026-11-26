(** Invert any recursively typed source row. The stored context, classifier
    and mark all match the queried tuple. The two child rows are taken from
    the very constructor that authenticated it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRankedRedexProgram ArithmeticPositiveSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedSpineView
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedApplication ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedTypedMarkView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedTypedMark.ArithmeticFusedSelectedTypedMark.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fs:=(nat->term).
Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation line:=ArithmeticFusedSelectedTypedMarkTable.line.
Local Abbreviation check:=ArithmeticPositiveSyntax.formula_of. Local Abbreviation xt:=(binary GExtend). Local Abbreviation Ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Definition invert_bounded G X Z n D t T l result (M:derives G(model X Z))(O:derives G(row X Z n D t T l))
 (go:forall K f r s,mv G K f->(forall i,i<19->derives K(Le(s i)(width(ren f X))))->derives K(Eq(rn f n)(s 17))->derives K(Eq(rn f D)(s 18))->derives K(Eq(rn f t)(term0 r s))->
 derives K(Eq(rn f T)(s 2))->derives K(Eq(rn f l)(mark r s))->derives K(header(ren f X)r s)->
 derives K(check(children r s)(rn f Z)(Succ(size(ren f X))))->derives K(rename_formula f result)):derives G result.
Proof.
 eapply ArithmeticFusedSelectedTypedMarkTable.open_bounded;[exact M|exact O|];intros J f s ext rooms whole.
 assert(choose:forall K r,mv G K f->(forall i,i<19->derives K(Le(s i)(width(ren f X))))->derives K(line(ren f X)r(rn f(key n D t T l))(rn f Z)s)->derives K(rename_formula f result)).
 { intros K r e room h;pose proof(and_left _ _ _ (and_left _ _ _ h))as fields;rewrite key_ren in fields.
   pose(head:=ArithmeticPairDeductions.second _ _ _ _ _ fields);pose(d1:=ArithmeticPairDeductions.second _ _ _ _ _ head);
   pose(d2:=ArithmeticPairDeductions.second _ _ _ _ _ d1);pose(d3:=ArithmeticPairDeductions.second _ _ _ _ _ d2);pose(d4:=ArithmeticPairDeductions.second _ _ _ _ _ d3).
   eapply(go K f r s e room);[eapply ArithmeticPairDeductions.first;exact head|eapply ArithmeticPairDeductions.first;exact d1|eapply ArithmeticPairDeductions.first;exact d2|
   eapply ArithmeticPairDeductions.first;exact d3|eapply ArithmeticPairDeductions.first;exact d4|eapply and_right;eapply and_left;exact h|eapply and_right;exact h]. }
 eapply or_elim;[exact whole|eapply(choose _ (Leaf false));[intros A h;apply under;exact(ext _ h)|intros i hm;apply under;exact(rooms i hm)|apply here]|].
 eapply or_elim;[apply here|eapply(choose _ (Leaf true));[intros A h;do 2 apply under;exact(ext _ h)|intros i hm;do 2 apply under;exact(rooms i hm)|apply here]|].
 eapply or_elim;[apply here|eapply(choose _ (Binder false));[intros A h;do 3 apply under;exact(ext _ h)|intros i hm;do 3 apply under;exact(rooms i hm)|apply here]|].
 eapply or_elim;[apply here|eapply(choose _ (Binder true));[intros A h;do 4 apply under;exact(ext _ h)|intros i hm;do 4 apply under;exact(rooms i hm)|apply here]|
 eapply(choose _ Application);[intros A h;do 4 apply under;exact(ext _ h)|intros i hm;do 4 apply under;exact(rooms i hm)|apply here]].
Qed.
Definition invert G X Z n D t T l result (M:derives G(model X Z))(O:derives G(row X Z n D t T l))
 (go:forall K f r s,mv G K f->derives K(Eq(rn f n)(s 17))->derives K(Eq(rn f D)(s 18))->derives K(Eq(rn f t)(term0 r s))->
 derives K(Eq(rn f T)(s 2))->derives K(Eq(rn f l)(mark r s))->derives K(header(ren f X)r s)->
 derives K(check(children r s)(rn f Z)(Succ(size(ren f X))))->derives K(rename_formula f result)):derives G result.
Proof. eapply invert_bounded;[exact M|exact O|intros K f r s m _;exact(go K f r s m)]. Qed.
Definition located G X n D m E f x T a b U o (N:derives G(Eq n m))(C:derives G(Eq D E))(F:derives G(Eq f a))
 (A:derives G(Eq x b))(B:derives G(Eq T U))(D0:derives G(ArithmeticOriginalApplicationOccurrences.origin X n D f x T o)):
 derives G(ArithmeticOriginalApplicationOccurrences.origin X m E a b U o).
Proof.
 pose proof(eq_subst G n m(ArithmeticOriginalApplicationOccurrences.origin(ren S X)(Var 0)(shift_term D)(shift_term f)(shift_term x)(shift_term T)(ArithmeticSuperdevelopmentSubstitutionInduction.ren S o))N)as first.
 pose proof(eq_subst G D E(ArithmeticOriginalApplicationOccurrences.origin(ren S X)(shift_term m)(Var 0)(shift_term f)(shift_term x)(shift_term T)(ArithmeticSuperdevelopmentSubstitutionInduction.ren S o))C)as second.
 rewrite !ArithmeticFusedSelectedSpineView.instantiate,!instantiate_shift_term in first,second.
 exact(ArithmeticFusedSelectedSpineView.transport G X m E f x T a b U o F A B(second(first D0))).
Qed.
Theorem application G X Z n D f x T l result (M:derives G(model X Z))(O:derives G(row X Z n D(binary TApp f x)T l))
 (go:forall K g o,mv G K g->derives K(Eq(rn g l)(label o))->
 derives K(ArithmeticOriginalApplicationOccurrences.origin(ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)o)->
 derives K(row(ren g X)(rn g Z)(rn g n)(rn g D)(rn g f)(binary TPi(o 0)(o 1))(o 10))->
 derives K(row(ren g X)(rn g Z)(rn g n)(rn g D)(rn g x)(o 0)(o 12))->derives K(rename_formula g result)):derives G result.
Proof.
 eapply invert;[exact M|exact O|];intros K g r s mv0 en ed et eT el A kids;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct r as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose(fn:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et));pose(arg:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et)).
 eapply(go K g(data s)mv0 el);[eapply located;[apply symmetry;exact en|apply symmetry;exact ed|exact fn|exact arg|apply symmetry;exact eT|exact A]| |].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ kids)];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption|exact fn].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption|exact arg].
Qed.
Theorem binder G X Z (bit:bool)n D x y T l result (M:derives G(model X Z))(O:derives G(row X Z n D(binary(if bit then TLam else TPi)x y)T l))
 (go:forall K f a i g W al bl,mv G K f->derives K(Eq(rn f l)(ArithmeticRankedRedexProgram.binder_stamp (if bit then g else Zero)i al bl))->
 derives K(ArithmeticWorkerBodyLabelledLambda.sorted(obs(ren f X))(rn f n)(rn f D)(rn f x)a i)->
 derives K(Ty(obs(ren f X))(Succ(rn f n))(xt(rn f D)(rn f x))(rn f y)W)->
 derives K(row(ren f X)(rn f Z)(rn f n)(rn f D)(rn f x)(unary TSort a)al)->
 derives K(row(ren f X)(rn f Z)(Succ(rn f n))(xt(rn f D)(rn f x))(rn f y)W bl)->derives K(rename_formula f result)):derives G result.
Proof.
 eapply invert;[exact M|exact O|];intros K f r s mv0 en ed et eT el H kids;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct bit;destruct r as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 1:pose proof(and_left _ _ _ H) as basic;clear H;rename basic into H.
 all:pose(ann:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et));pose(body:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et));
 pose(ctx:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ (symmetry _ _ _ ed)ann);
 eapply(go K f(s 3)(s 5)(s 6)(s 4)(s 7)(s 8)mv0 el).
 all:try solve[apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_left;eapply and_right;exact H];
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption|exact ann]|eapply and_right;eapply and_left;eapply and_right;exact H]].
 all:try solve[eapply ArithmeticFactTransport.transport;[|eapply and_right;eapply and_right;exact H];repeat first[split|exact tt|apply eq_reflexivity|apply successor;apply symmetry;exact en|exact ctx|exact body]].
 all:try solve[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ kids)];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption|exact ann]].
 all:eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];repeat first[split|exact tt|apply eq_reflexivity|apply successor;apply symmetry;exact en|exact ctx|exact body].
Qed.
End ArithmeticFusedSelectedTypedMarkView.
Print Assumptions ArithmeticFusedSelectedTypedMarkView.application.
