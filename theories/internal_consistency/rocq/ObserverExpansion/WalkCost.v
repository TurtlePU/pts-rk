(** Quantitative soundness of the demand walk at every accepted graph row.
    The two output rows refer to the numeric witnesses written by that row. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkCostNodes.
From ObserverExpansion Require WalkProgram WalkView WalkInduction.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma bank_shape G z a b q d xs ds ys es e (M:derives G(WalkView.globals z))
 (P:derives G(ask(z 1)(z 0)(WalkProgram.row false a b q d xs ds ys es e))):derives G(Not(Eq marker q)).
Proof. eapply(WalkView.inspector _ z false [a;b;q;d;xs;ds;ys;es;e] _ M P).
 intros i inc J f move eq c _ _;destruct i;cbn [WalkView.group In] in inc;try solve[exfalso;intuition discriminate];
 apply imp_intro;pose proof(under J (Eq marker(rn f q)) _ (eq 2)) as X;
 pose proof(ArithmeticEquality.transitivity _ _ _ _ X (ArithmeticEquality.symmetry _ _ _ (here J (Eq marker(rn f q))))) as F.
 - eapply imp_elim;[apply(ArithmeticCallBounds.numeral_distinct (tag_number GEmpty)(tag_number CAbstraction));discriminate|exact F].
 - exact(ArithmeticTreeDeductions.pair_small _ (Var 2)(Var 8)(tag_number CAbstraction)(tag_bound _) F).
Qed.
Definition target t:=fn(width(Var 14))(Var 13)t(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8).
Definition setup:=And(WalkView.globals Var)(And(Le(Var 0)(Var 5))(assume(Var 5)(Var 4))).
Lemma setup_at z:subst_formula z setup=And(WalkView.globals z)(And(Le(z 0)(z 5))(assume(z 5)(z 4))).
Proof. unfold setup,WalkView.globals,WalkProgram.model;cbn [subst_formula];rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;unfold assume;rewrite model_sub;reflexivity. Qed.
Lemma at_fields t z a b q d xs ds ys es e:subst_formula(with_fields[a;b;q;d;xs;ds;ys;es;e]z)(target t)=
 fn(width(z 5))(z 4)t q d xs ds ys es e.
Proof. unfold target;rewrite fn_sub;reflexivity. Qed.
Lemma at_row t z a b q d xs ds ys es e:WalkInduction.value target z(WalkProgram.row t a b q d xs ds ys es e)=
 fn(width(z 5))(z 4)t q d xs ds ys es e.
Proof. destruct t;unfold WalkInduction.value;apply at_fields. Qed.
Local Ltac step M Q E:=apply start;intros J f p k m j move D B;pose proof(move_model _ _ _ _ _ move M) as N;
 pose proof(move _ Q) as qfit;pose proof(move _ E) as efit.
Local Ltac moved move H:=let h:=fresh in pose proof(move _ H) as h;rewrite fn_ren in h;exact h.
Lemma branches:WalkInduction.cases setup target.
Proof. intros i G z Z C ext guard P I;rewrite setup_at in Z;pose proof(and_left _ _ _(and_right _ _ _ Z)) as Fit;pose proof(and_right _ _ _(and_right _ _ _ Z)) as M.
 pose proof(transitive _ _ _ _ (within _ _ _ _ _ 2 P) Fit) as Q;pose proof(transitive _ _ _ _ (within _ _ _ _ _ 8 P) Fit) as E.
 destruct i;cbn [WalkProgram.output];rewrite at_row;try apply keep.
 - pose proof(transitive _ _ _ _ (within _ _ _ _ _ 6 P) Fit) as Y;pose proof(transitive _ _ _ _ (within _ _ _ _ _ 7 P) Fit) as S.
   step M Q E;eapply var_cost;[exact N|exact qfit|exact efit|exact(move _ Y)|exact(move _ S)|exact D|exact B].
 - pose proof(fst I) as H;cbn [WalkProgram.children] in H;rewrite at_row in H.
   step M Q E;eapply lam_input;[exact N|exact qfit|exact efit|moved move H|exact D|exact B].
 - pose proof(fst I) as R;pose proof(fst(snd I)) as L;cbn [WalkProgram.children] in R,L;rewrite at_row in R,L.
   pose proof(bank_shape G z _ _ _ _ _ _ _ _ _ (and_left _ _ _ Z)(fst C)) as dom.
   step M Q E;eapply app_input;[exact N|exact qfit|exact efit|exact(move _ dom)|moved move L|moved move R|exact D|exact B].
 - pose proof(fst I) as R;pose proof(fst(snd I)) as L;cbn [WalkProgram.children] in R,L;rewrite at_row in R,L.
   step M Q E;eapply cons_input;[exact N|exact qfit|exact efit|moved move L|moved move R|exact D|exact B].
Qed.
Theorem quantitative_at G V H R W K B tag a b q d xs ds ys es e p k m j
 (M:derives G(WalkProgram.model V R W H))(N:derives G(assume B K))(Fit:raw_fit G B V)
 (walk:derives G(ask H V(WalkProgram.row tag a b q d xs ds ys es e)))
 (input:derives G(cost(width B)K tag q d p k))(bank:derives G(cost(width B)K false xs ds m j)):
 derives G(out(width B)K tag q e ys es p k m j).
Proof. pose(z:=regs[V;H;R;W;K;B]).
 pose proof(WalkInduction.run G z tag [a;b;q;d;xs;ds;ys;es;e] target setup ltac:(intro;apply fn_small) branches
 eq_refl M ltac:(rewrite setup_at;apply and_intro;[exact M|apply and_intro;assumption]) walk) as A.
 rewrite at_fields in A;exact(receive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A input bank).
Qed.
Theorem quantitative G V H R W K tag a b q d xs ds ys es e p k m j
 (M:derives G(WalkProgram.model V R W H))(N:derives G(assume V K))
 (walk:derives G(ask H V(WalkProgram.row tag a b q d xs ds ys es e)))
 (input:derives G(cost(width V)K tag q d p k))(bank:derives G(cost(width V)K false xs ds m j)):
 derives G(out(width V)K tag q e ys es p k m j).
Proof. eapply quantitative_at;[exact M|exact N|apply reflexive|exact walk|exact input|exact bank]. Qed.
Print Assumptions quantitative_at.
Print Assumptions quantitative.
