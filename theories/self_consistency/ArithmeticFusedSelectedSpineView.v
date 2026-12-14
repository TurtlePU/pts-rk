(** Read a chosen source application and both of its proper source
    children from a table entry. Equality of the encoded coordinates
    identifies the literal typing, product and decoration at this node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticPairDeductions
 ArithmeticInductionSyntax ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration ArithmeticNormalizedApplicationOrigin
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model.
Lemma orig_ext X n D f x T o p (e:forall j,o j=p j):orig X n D f x T o=orig X n D f x T p.
Proof. unfold orig,ArithmeticApplicationGradeDecoration.typed,ArithmeticNormalizedApplicationOrigin.parts,ArithmeticApplicationGradeDecoration.marked;repeat rewrite e;reflexivity. Qed.
Lemma instantiate X n D f x T o z:inst z (orig (ren S X)n D f x T (act S o))=
 orig X (st(replace_zero z)n)(st(replace_zero z)D)(st(replace_zero z)f)(st(replace_zero z)x)(st(replace_zero z)T)o.
Proof. unfold inst;rewrite orig_sub,sub_shift;apply orig_ext;intro j;apply instantiate_shift_term. Qed.
Definition transport G X n D f x T f' x' T' o (E:derives G (Eq f f'))(F:derives G (Eq x x'))(C:derives G (Eq T T'))
 (O:derives G (orig X n D f x T o)):derives G (orig X n D f' x' T' o).
Proof.
 pose proof (eq_subst G f f' (orig (ren S X)(shift_term n)(shift_term D)(Var 0)(shift_term x)(shift_term T)(act S o)) E) as p.
 pose proof (eq_subst G x x' (orig (ren S X)(shift_term n)(shift_term D)(shift_term f')(Var 0)(shift_term T)(act S o)) F) as q.
 pose proof (eq_subst G T T' (orig (ren S X)(shift_term n)(shift_term D)(shift_term f')(shift_term x')(Var 0)(act S o)) C) as r.
 rewrite !instantiate,!instantiate_shift_term in p,q,r;exact (r (q (p O))).
Defined.
Definition branch X Z t T l:=Or(Not(app_head t))(row X Z t T l).
Lemma branch_inst X Z t T l z:inst z (branch(ren S X)(shift_term Z)t(shift_term T)(shift_term l))=branch X Z (st(replace_zero z)t) T l.
Proof. unfold inst,branch;cbn [subst_formula Not];rewrite app_sub,row_sub,sub_shift,!instantiate_shift_term;reflexivity. Qed.
Definition move_branch G X Z t t' T l (E:derives G (Eq t t'))(B:derives G (branch X Z t T l)):derives G (branch X Z t' T l).
Proof. pose proof (eq_subst G t t' (branch(ren S X)(shift_term Z)(Var 0)(shift_term T)(shift_term l)) E) as a;rewrite !branch_inst in a;exact (a B). Defined.
Definition read G X n D Z t T l result (M:derives G (model X n D Z))(E:derives G (row X Z t T l))
 (go:forall J g f x o,mv G J g->derives J (Eq (rn g t)(app f x))->derives J (orig (ren g X)(rn g n)(rn g D) f x (rn g T)o)->
 derives J (Eq (rn g l)(label o))->derives J (branch (ren g X)(rn g Z) f (pi(o 0)(o 1))(o 10))->
 derives J (branch (ren g X)(rn g Z) x (o 0)(o 12))->derives J (rename_formula g result)):derives G result.
Proof.
 eapply ArithmeticFusedSelectedSpineTable.open_row;[exact M|exact E|].
 intros J g s m P;rewrite key_ren in P.
 pose (test:=and_left _ _ _ P);pose (comparison:=and_left _ _ _ test);pose (args:=ArithmeticPairDeductions.second _ _ _ _ _ comparison).
 pose (rest:=ArithmeticPairDeductions.second _ _ _ _ _ args);pose (ty:=symmetry _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ rest)).
 pose (children:=and_right _ _ _ P).
 eapply (go J g (s 0)(s 1)(data s) m).
 - eapply ArithmeticPairDeductions.first;exact args.
 - eapply transport;[apply eq_reflexivity|apply eq_reflexivity|exact ty|eapply and_right;exact test].
 - eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact rest.
 - eapply and_left;exact children.
 - eapply and_right;exact children.
Qed.
Definition view G X n D Z f x T l result (M:derives G (model X n D Z))(E:derives G (row X Z (app f x) T l))
 (go:forall J g o,mv G J g->derives J (orig (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)o)->
 derives J (Eq (rn g l)(label o))->derives J (branch (ren g X)(rn g Z)(rn g f)(pi(o 0)(o 1))(o 10))->
 derives J (branch (ren g X)(rn g Z)(rn g x)(o 0)(o 12))->derives J (rename_formula g result)):derives G result.
Proof.
 eapply read;[exact M|exact E|].
 intros J g f' x' o m raw src label0 left right;rewrite binary_rename in raw.
 pose (fn:=symmetry _ _ _ (binary_first _ _ _ _ _ _ raw));pose (arg:=symmetry _ _ _ (binary_second _ _ _ _ _ _ raw)).
 eapply (go J g o m);[eapply transport;[exact fn|exact arg|apply eq_reflexivity|exact src]|exact label0|eapply move_branch;[exact fn|exact left]|eapply move_branch;[exact arg|exact right]].
Qed.
End ArithmeticFusedSelectedSpineView.
Print Assumptions ArithmeticFusedSelectedSpineView.view.
