(** Quantify the price in EA at any formed result of a privately accepted
    observation. All recursive calls use the physical witness fields. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export Measure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma lam_given G V K x q d p (M:derives G(assume V K))(Q:raw_fit G V(pair_term x q))(D:raw_fit G V(unary CAbstraction d))
 (H:derives G(handler V K true q d))(F:derives G(ask K(width V)(fm true(pair_term x q)p))):
 derives G(weight V K true(pair_term x q)(unary CAbstraction d)p).
Proof. eapply(mass_pair _ _ _ true _ _ _ _ M F);intros J f u v move L R E;rewrite weight_ren.
 eapply price_equal;[exact E|];apply lam_finish;
 [exact(move_model _ _ _ _ _ move M)|exact(move _ Q)|exact(move _ D)|exact L|exact(invoke_handler _ _ _ _ _ _ _ _ _ move H R)]. Qed.
Lemma cons_given G V K q x d s p (M:derives G(assume V K))(Q:raw_fit G V(pair_term q x))(D:raw_fit G V(pair_term d s))
 (X:derives G(handler V K true q d))(Y:derives G(handler V K false x s))(F:derives G(ask K(width V)(fm false(pair_term q x)p))):
 derives G(weight V K false(pair_term q x)(pair_term d s)p).
Proof. eapply(mass_pair _ _ _ false _ _ _ _ M F);intros J f u v move L R E;rewrite weight_ren.
 eapply price_equal;[exact E|];apply cons_finish;
 [exact(move_model _ _ _ _ _ move M)|exact(move _ Q)|exact(move _ D)|exact(invoke_handler _ _ _ _ _ _ _ _ _ move X L)|exact(invoke_handler _ _ _ _ _ _ _ _ _ move Y R)]. Qed.
Lemma app_given G V K q x d s p (M:derives G(assume V K))(Q:raw_fit G V q)(D:raw_fit G V(pair_term x(pair_term d s)))
 (A:raw_fit G V(pair_term x q))(B:derives G(mass V K false x))
 (X:derives G(handler V K true(pair_term x q)d))(Y:derives G(handler V K false x s))(F:derives G(ask K(width V)(fm true q p))):
 derives G(weight V K true q(pair_term x(pair_term d s))p).
Proof.
 eapply(open_row _ _ _ _ _ _ _ B);intros J f u move _ L;rewrite weight_ren.
 pose proof(move_model _ _ _ _ _ move M) as N;pose proof(move_mass _ _ _ _ _ _ _ _ move F) as R.
 pose(a:=regs[rn f x;rn f q;u;rn f p]).
 pose proof(form_row J (rn f V)(rn f K) true (pair_term(rn f x)(rn f q))(mass_arrow u(rn f p)) arrow a eq_refl (move _ A) N (L,(R,tt))) as pair.
 eapply app_finish;[exact N|exact(move _ Q)|exact(move _ D)|exact R|exact(invoke_handler _ _ _ _ _ _ _ _ _ move X pair)|exact(invoke_handler _ _ _ _ _ _ _ _ _ move Y L)].
Qed.
Definition weight_target b:=handler(Var 5)(Var 9)b(Var 3)(Var 4).
Definition joint:=And(globals true Var)cost_assumption.
Lemma weight_at e b a E t q d:result weight_target b e [a;E;t;q;d]=handler(e 0)(e 4)b q d.
Proof. unfold result,weight_target;rewrite handler_sub;reflexivity. Qed.
Local Ltac shrink := first [apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];
 first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];apply ArithmeticPairDeductions.left_bound].
Local Ltac get_child G e I C idx tag name :=
 let c:=constr:(C idx _ _ eq_refl) in lazymatch type of c with derives _ (fact _ _ _ ?xs)=>
 pose proof(here_prior G true false weight_target e _ tag xs I eq_refl ltac:(shrink) c) as name;rewrite weight_at in name end.
Local Ltac intro_cost M Q D := apply start_handler;intros J f p move F;
 pose proof(move_model _ _ _ _ _ move M) as N;pose proof(move _ Q) as Q';pose proof(move _ D) as D'.
Local Ltac move_handler move H := let Y:=fresh in pose proof(move _ H) as Y;rewrite handler_ren in Y;exact Y.
Lemma source_weights:cases true false joint weight_target.
Proof.
 intros t k inc;destruct t,k;cbn [group In] in inc;try solve [exfalso;intuition discriminate];intros G e T C P I;
 unfold joint in T;cbn [subst_formula] in T;rewrite global_sub,assume_at in T;
 pose proof(and_right _ _ _ T) as M;pose proof(within _ _ _ _ _ 3 P) as Q;pose proof(within _ _ _ _ _ 4 P) as D;
 cbn [head_at source_head snd];rewrite weight_at.
 - intro_cost M Q D;eapply price_equal;[exact(leaf_mass _ _ _ true p N F)|].
   exact(weight_row _ _ _ true(atom NZero)(atom CSort)(Succ Zero)(Succ Zero) sort_leaf Var eq_refl Q' D' N tt).
 - intro_cost M Q D;exact(weight_row _ _ _ true(rn f(Var 3))(atom CVar)p p var_leaf (regs[rn f(Var 3);p]) eq_refl Q' D' N (F,tt)).
 - get_child G e I C 0 true H. intro_cost M Q D;eapply lam_given;[exact N|exact Q'|exact D'|move_handler move H|exact F].
 - get_child G e I C 1 true X. get_child G e I C 2 false Y.
   pose proof(within _ _ _ _ _ 3 (C 1 _ _ eq_refl)) as A.
   pose proof(original_mass G (e 0)(e 2)(e 3)(e 1)(e 4) false (Var 5)(and_left _ _ _ T) M (C 0 _ _ eq_refl)) as B.
   intro_cost M Q D;eapply app_given;[exact N|exact Q'|exact D'|exact(move _ A)|pose proof(move _ B) as Z;rewrite mass_ren in Z;exact Z|move_handler move X|move_handler move Y|exact F].
 - intro_cost M Q D;eapply price_equal;[exact(leaf_mass _ _ _ false p N F)|].
   exact(weight_row _ _ _ false(atom GEmpty)(atom GEmpty) Zero Zero no_args Var eq_refl Q' D' N tt).
 - get_child G e I C 0 true X. get_child G e I C 1 false Y.
   intro_cost M Q D;eapply cons_given;[exact N|exact Q'|exact D'|move_handler move X|move_handler move Y|exact F].
Qed.
Lemma handler_small V K b q d:bounded(handler V K b q d).
Proof. apply bounded_all,bounded_imp;[apply fact_bounded|apply witness_small]. Qed.
Theorem original_handler G V R m H K b a E t q d (S:derives G(ObservationProgram.model V R m H))
 (M:derives G(assume V K))(P:derives G(fact H(Succ V)(op false b)[a;E;t;q;d])):derives G(handler V K b q d).
Proof. pose(e:=parameters V H R m K).
 pose proof(RowInduction.run true false joint weight_target ltac:(intro;apply handler_small) source_weights G e b [a;E;t;q;d] eq_refl S) as F.
 assert(J:derives G(subst_formula e joint)) by (unfold joint;cbn [subst_formula];rewrite global_sub,assume_at;apply and_intro;assumption).
 specialize(F J P);rewrite weight_at in F;exact F.
Qed.
Definition measured V K b q d:=BEx (Succ V)(And
 (ask(shift_term K)(width(shift_term V))(fm b(shift_term q)(Var 0)))
 (weight(shift_term V)(shift_term K)b(shift_term q)(shift_term d)(Var 0))).
Theorem original_weight G V R m H K b a E t q d (S:derives G(ObservationProgram.model V R m H))
 (M:derives G(assume V K))(P:derives G(fact H(Succ V)(op false b)[a;E;t;q;d]))
 (Q:derives G(fact H(Succ V)(op true b)[q])):derives G(measured V K b q d).
Proof. pose proof(original_handler _ _ _ _ _ _ _ _ _ _ _ _ S M P) as h.
 pose proof(original_mass _ _ _ _ _ _ _ _ S M Q) as mrow.
 eapply(ex_elim _ _ _ mrow);eapply(ex_intro _ _ (Var 0));unfold inst,measured;cbn [rename_formula subst_formula];
 unfold ask,fm;cbn [fst snd];rewrite fact_rename,weight_ren,fact_subst,weight_sub;
 cbn [map rename_term lift_rename subst_term replace_zero];rewrite ?width_ren,?ArithmeticFormulaActions.rename_shift,?width_sub,?instantiate_shift_term;
 apply and_intro;[exact(and_left _ _ _(here _ _))|apply and_intro;[exact(and_right _ _ _(here _ _))|]].
 apply read_handler;[rewrite <-handler_ren;apply under,renaming,h|exact(and_right _ _ _(here _ _))].
Qed.
Print Assumptions original_handler.
Print Assumptions original_weight.
