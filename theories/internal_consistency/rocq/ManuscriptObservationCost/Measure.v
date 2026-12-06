(** A bounded induction target consumes the mass of the exact result token.
    Child handlers can be applied to masses opened in any extended context. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export MassView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Lemma width_sub V f:subst_term f(width V)=width(subst_term f V). Proof. reflexivity. Qed.
Lemma width_ren V f:rn f(width V)=width(rn f V). Proof. reflexivity. Qed.
Definition handler V K b q d:=BAll (width V)
 (Imp (ask(sh K)(width(sh V))(fm b(sh q)(Var 0))) (weight(sh V)(sh K)b(sh q)(sh d)(Var 0))).
Lemma handler_sub V K b q d f:subst_formula f(handler V K b q d)=handler(subst_term f V)(subst_term f K)b(subst_term f q)(subst_term f d).
Proof. unfold handler,BAll,ask,fm;cbn [subst_formula fst snd];rewrite fact_subst,weight_sub;
 cbn [map subst_term lift_subst];rewrite !width_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma handler_ren V K b q d f:rename_formula f(handler V K b q d)=handler(rn f V)(rn f K)b(rn f q)(rn f d).
Proof. unfold handler,BAll,ask,fm;cbn [rename_formula fst snd];rewrite fact_rename,weight_ren;
 cbn [map rename_term lift_rename];rewrite !width_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma start_handler G V K b q d
 (use:forall J f p,mv G J f->derives J(ask(rn f K)(width(rn f V))(fm b(rn f q)p))->
 derives J(weight(rn f V)(rn f K)b(rn f q)(rn f d)p)):derives G(handler V K b q d).
Proof. apply all_intro,imp_intro,imp_intro;apply(use _ S (Var 0));[intros A D;do 2 apply under;apply renaming,D|apply here]. Qed.
Lemma read_handler G V K b q d p (H:derives G(handler V K b q d))(F:derives G(ask K(width V)(fm b q p))):
 derives G(weight V K b q d p).
Proof. pose proof(all_elim _ _ p H) as D;unfold inst in D;cbn [subst_formula] in D;
 unfold ask,fm in D;cbn [fst snd] in D;rewrite fact_subst,weight_sub in D;cbn [map subst_term replace_zero] in D;
 rewrite !width_sub,!instantiate_shift_term in D;eapply imp_elim;[eapply imp_elim;[exact D|exact(within _ _ _ _ _ 1 F)]|exact F]. Qed.
Lemma invoke_handler G J f V K b q d p (move:mv G J f)(H:derives G(handler V K b q d))
 (F:derives J(ask(rn f K)(width(rn f V))(fm b(rn f q)p))):derives J(weight(rn f V)(rn f K)b(rn f q)(rn f d)p).
Proof. apply read_handler;[pose proof(move _ H) as P;rewrite handler_ren in P;exact P|exact F]. Qed.
Lemma move_mass G J f V K b q p (move:mv G J f)(H:derives G(ask K(width V)(fm b q p))):
 derives J(ask(rn f K)(width(rn f V))(fm b(rn f q)(rn f p))).
Proof. pose proof(move _ H) as P;unfold ask,fm in P;cbn [fst snd] in P;rewrite fact_rename in P;exact P. Qed.
Lemma lam_finish G V K x q d u p
 (M:derives G(assume V K))(Q:raw_fit G V(pair_term x q))(D:raw_fit G V(unary CAbstraction d))
 (X:derives G(ask K(width V)(fm false x u)))(Y:derives G(weight V K true q d p)):
 derives G(weight V K true(pair_term x q)(unary CAbstraction d)(mass_arrow u p)).
Proof.
 eapply(open_row _ _ _ _ _ _ _ Y);intros J f h move _ R;rewrite weight_ren.
 pose(a:=regs[rn f x;rn f q;rn f d;rn f u;rn f p;h]).
 eapply(weight_row J (rn f V)(rn f K) true (pair_term(rn f x)(rn f q))(unary CAbstraction(rn f d))
 (mass_arrow(rn f u)(rn f p))(Add(mass_arrow(rn f u)(rn f p))h) lambda a eq_refl);
 [exact(move _ Q)|exact(move _ D)|exact(move_model _ _ _ _ _ move M)|exact(move_mass _ _ _ _ _ _ _ _ move X,(R,tt))].
Qed.
Lemma cons_finish G V K q x d s p u
 (M:derives G(assume V K))(Q:raw_fit G V(pair_term q x))(D:raw_fit G V(pair_term d s))
 (X:derives G(weight V K true q d p))(Y:derives G(weight V K false x s u)):
 derives G(weight V K false(pair_term q x)(pair_term d s)(Add p u)).
Proof.
 eapply(open_two _ _ _ _ _ _ _ _ _ _ X Y);intros J f h j move L R;rewrite weight_ren.
 pose(a:=regs[rn f q;rn f x;rn f d;rn f s;rn f p;rn f u;h;j]).
 eapply(weight_row J (rn f V)(rn f K) false (pair_term(rn f q)(rn f x))(pair_term(rn f d)(rn f s))
 (Add(rn f p)(rn f u))(Add h j) more_args a eq_refl);
 [exact(move _ Q)|exact(move _ D)|exact(move_model _ _ _ _ _ move M)|exact(L,(R,tt))].
Qed.
Lemma app_finish G V K q x d s p u
 (M:derives G(assume V K))(Q:raw_fit G V q)(D:raw_fit G V(pair_term x(pair_term d s)))
 (F:derives G(ask K(width V)(fm true q p)))
 (X:derives G(weight V K true(pair_term x q)d(mass_arrow u p)))(Y:derives G(weight V K false x s u)):
 derives G(weight V K true q(pair_term x(pair_term d s))p).
Proof.
 eapply(open_two _ _ _ _ _ _ _ _ _ _ X Y);intros J f h j move L R;rewrite weight_ren.
 pose(a:=regs[rn f q;rn f x;rn f d;rn f s;rn f p;rn f u;h;j]).
 eapply(weight_row J (rn f V)(rn f K) true (rn f q)(pair_term(rn f x)(pair_term(rn f d)(rn f s)))
 (rn f p)(cost_app(rn f p)h j) application a eq_refl);
 [exact(move _ Q)|exact(move _ D)|exact(move_model _ _ _ _ _ move M)|exact(move_mass _ _ _ _ _ _ _ _ move F,(L,(R,tt)))].
Qed.
