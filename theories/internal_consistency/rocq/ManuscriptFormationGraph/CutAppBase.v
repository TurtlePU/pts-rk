(** Source bounds for the cut root, carried into the weak traversal. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutSpine CutCodomain.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticPairDeductions
 ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition base (e:env):=fun i=>nth i[e 15;binary GExtend(e 13)(e 14);e 12;e 13;e 16]Zero.
Theorem root G e q p
 (arg:derives G(fact(e 2)(Succ(e 1))Tree[q;tj(e 12)(e 13)(e 16)(e 14)]))
 (family:derives G(fact(e 2)(Succ(e 1))Tree[p;CutCodomain.old e]))
 (width:derives G(Le(e 1)(e 7))):derives G(CutSpine.certified e(CutSpine.cut_base e)).
Proof.
 pose(fm:=CutCodomain.label_fields _ _ _ _ _ _ _ _ family);pose(op:=CutCodomain.label_fields _ _ _ _ _ _ _ _ arg).
 assert(u:derives G(Le(e 16)(e 1))).
 { eapply transitive;[|exact(Workspace.field _ _ _ _ _ 1 arg)];cbn[nth];unfold tj,unary;do 2(eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]);eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 apply(CutSpine.certify _ _ (base e));[|exact(fst(fst fm))|exact(snd(fst fm))].
 intros [|[|[|[|[|i]]]]] idx;try lia.
 all:eapply transitive;[|exact width];first[exact(fst(fst fm))|exact(snd(fst fm))|exact(fst(fst op))|exact(snd(fst op))|exact u].
Qed.
Lemma shift_tip G e x y (eq:derives G(Eq x y))(a:derives G(CutSpine.certified e x)):derives G(CutSpine.certified e y).
Proof.
 eapply(RoundLogic.eliminate G 5 _ CutSpine.bound_template[x]e _ a).
 intros J f m v fits data;cbn[map]in data;rewrite CutSpine.bound_at in data.
 unfold CutSpine.certified;rewrite RoundLogic.locals_ren;cbn[map];eapply(RoundLogic.introduce J 5 _ _ _ _ v fits);rewrite CutSpine.bound_at.
 apply and_intro;[eapply ArithmeticEquality.transitivity;[exact(and_left _ _ _ data)|exact(m _ eq)]|exact(and_right _ _ _ data)].
Qed.
Theorem tip G cut e T x i z (origin:derives G(CutSpine.certified e x))
 (path:derives G(CutSpine.path cut e T x i z)):derives G(CutSpine.certified e z).
Proof. eapply or_elim;[exact(and_right _ _ _ path)| |apply here].
 eapply shift_tip;[apply ArithmeticEquality.symmetry,here|apply under,origin]. Qed.
Lemma coordinate G xs ys i (len:i<length xs)(sizes:length xs=length ys)
 (same:derives G(Eq(codes xs)(codes ys))):derives G(Eq(nth i xs Zero)(nth i ys Zero)).
Proof. revert ys i len sizes same;induction xs as [|x xs IH];intros [|y ys] [|i] len sizes same;cbn in len,sizes;try lia.
 - exact(ArithmeticPairDeductions.first _ _ _ _ _ same).
 - exact(IH ys i ltac:(lia) ltac:(lia) (ArithmeticPairDeductions.second _ _ _ _ _ same)).
Qed.
Theorem field G e v i (index:i<5)(record:derives G(CutSpine.certified e(CutSpine.tip v))):
 derives G(Le(v i)(if Nat.ltb i 2 then e 1 else e 7)).
Proof.
 eapply(RoundLogic.eliminate G 5 _ CutSpine.bound_template[CutSpine.tip v]e _ record).
 intros J f m w fits data;cbn[map]in data;rewrite CutSpine.bound_at in data.
 pose proof(and_left _ _ _ data)as eq;unfold CutSpine.tip,CutSpine.state in eq;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in eq.
 pose(r:=coordinate J [w 0;w 1;w 2;w 3;w 4] [rn f(v 0);rn f(v 1);rn f(v 2);rn f(v 3);rn f(v 4)] i ltac:(cbn;lia)eq_refl eq).
 destruct i as [|[|[|[|[|i]]]]];try lia;cbn[nth map Nat.ltb]in r.
 all:eapply left_equality;[exact r|first[exact(and_left _ _ _(and_right _ _ _ data))|exact(and_right _ _ _(and_right _ _ _ data))|apply fits;lia]].
Qed.
Print Assumptions root.
Print Assumptions field.
