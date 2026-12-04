(** Recheck the identical tree or list of witnesses in one preallocated
    window. Its width depends only on the five fields and the raw index
    window, independently of the width or code of the source observer. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import RowInduction.
From ManuscriptObserverWindow Require Import ReplayNodes.
From ManuscriptObserverWindow Require AccessWindow VariableParts FormationWindow.
From ObserverExpansion Require Import BankBounds.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row V H:=(fact H(Succ V)).
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Lemma permit_ren B i d xs f:rename_formula f(permit B i d xs)=permit(rn f B)(rn f i)(rn f d)(map(rn f)xs).
Proof. unfold permit;cbn[rename_formula];rewrite points_ren;reflexivity. Qed.
Ltac normalize := cbn[map];repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticCallSyntax.pair_rename|
 rewrite ArithmeticArgumentPruning.unary_rename].
Lemma introduce G e b a E s q d (use:forall J f i,Rows.extends G J f->
 derives J(permit(rn f(e 6))i(rn f d)[rn f a;rn f E;rn f s;rn f q;rn f d])->
 derives J(row(rn f(e 4))(rn f(e 5))(Views.op false b)[rn f a;rn f E;rn f s;rn f q;rn f d])):
 derives G(branch b e [a;E;s;q;d]d).
Proof. apply all_intro,imp_intro,imp_intro;eapply(use _ S (Var 0));[intros A P;do 2 apply under;apply renaming,P|apply here]. Qed.
Lemma var G e a E j q i (M:derives G(tab e))
 (P:derives G(permit(e 6)i(atom CVar)[a;E;unary TVar j;q;atom CVar]))(D:derives G(row(e 0)(e 1)Tree[a;E;unary TVar j;q;atom CVar])):
 derives G(row(e 4)(e 5)Tree[a;E;unary TVar j;q;atom CVar]).
Proof.
 eapply VariableParts.view;[exact(and_left _ _ _ M)|exact D|]. intros J f n mv lookup num;rewrite fact_rename;normalize.
 pose proof(mv _ M) as t;rewrite tab_ren in t. pose proof(mv _ P) as paid;rewrite permit_ren in paid;cbn[map] in paid;
 rewrite ArithmeticArgumentPruning.unary_rename in paid.
 change (derives J(permit(rn f(e 6))(rn f i)(atom CVar)[rn f a;rn f E;unary TVar(rn f j);rn f q;atom CVar])) in paid.
 assert(nsmall:derives J(Le n(rn f(e 6)))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(field_bound _ _ _ _ _ 1 num)|].
   exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ t))). }
 assert(nfit:derives J(Le n(limit(rn f(e 6))))) by (apply raw_fit,nsmall).
 eapply Rows.variable;[model_of t|room_of t| | |exact num].
 - cbn[Rows.fits];repeat split;first[exact tt|exact nfit|eapply WindowPrices.fit;[exact(and_left _ _ _ paid)|field_price paid]].
 - eapply (AccessWindow.recheck _ _ _ _ _ _ _ _ _ _ true _ n _ (and_left _ _ _ t));[model_of t|room_of t|
    eapply WindowPrices.fit;[exact(and_left _ _ _ paid)|field_price paid]|exact nfit|
    eapply WindowPrices.fit;[exact(and_left _ _ _ paid)|field_price paid]|exact(Rows.within _ _ _ _ _ 1 lookup)|exact lookup].
Qed.
Local Ltac child_at G e I C idx b :=
 let c:=constr:(C idx _ _ eq_refl) in lazymatch type of c with derives _ (fact _ _ _ ?ys)=>
 let p:=fresh in pose proof(here_prior G true false query e _ b ys I eq_refl
 ltac:(first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]]) c) as p;
 rewrite at_fields in p;exact p end.
Local Ltac enter J f i mv p m :=
 eapply introduce;intros J f i mv p;normalize;cbn[map] in p;repeat first[rewrite ArithmeticCallSyntax.pair_rename in p|
 rewrite ArithmeticBinaryConstructors.binary_rename in p|rewrite ArithmeticArgumentPruning.unary_rename in p];
 let h:=fresh in pose proof(mv _ m) as h;rewrite tab_ren in h.
Local Ltac move_branch mv h:=let k:=fresh in pose proof(mv _ h) as k;rewrite branch_ren in k;
 cbn[map] in k;repeat first[rewrite ArithmeticCallSyntax.pair_rename in k|rewrite ArithmeticBinaryConstructors.binary_rename in k];exact k.
Lemma cases:RowInduction.cases true false (tab Var) query.
Proof.
 intros b k inc;destruct b,k;cbn[group In] in inc;try solve[exfalso;intuition discriminate];
 intros G e M C D I;rewrite tab_sub in M;cbn[head_at source_head snd];rewrite at_fields.
 - enter J f i carry0 paid M. eapply ObservationProgram.sort_observed;[match goal with t:derives _ (tab _) |- _=>model_of t end|].
   assert (F:Rows.fits J (limit(rn f(e 6)))[rn f(Var 0);rn f(Var 1)]) by (fields_fit paid).
   eapply transitive;[Rows.charge J (limit(rn f(e 6))) [rn f(Var 0);rn f(Var 1)] F
     (invoke Tree[Var 0;Var 1;unary TSort(Var 0);atom NZero;atom CSort])|match goal with t:derives _ (tab _) |- _=>room_of t end].
 - enter J f i carry0 paid M.
   change (derives G(row(e 0)(e 1)Tree[Var 0;Var 1;unary TVar(Var 2);Var 3;atom CVar])) in D.
   pose proof(carry0 _ D) as orig;rewrite fact_rename in orig;cbn[map] in orig;rewrite ArithmeticArgumentPruning.unary_rename in orig.
   eapply (var J (act f e));[assumption|exact paid|exact orig].
 - assert(body:derives G(branch true e [Var 0;cell(Var 1)(Var 4);Var 3;Var 5;Var 6](Var 6))) by (child_at G e I C 0 true).
   enter J f i carry0 paid M;eapply (ReplayNodes.lam J (act f e));[assumption|exact paid|move_branch carry0 body].
 - assert(head:derives G(branch true e [Var 0;Var 1;Var 2;pair_term(Var 5)(Var 4);Var 6](Var 6))) by (child_at G e I C 1 true).
   assert(tail:derives G(branch false e [Var 0;Var 1;Var 3;Var 5;Var 7](Var 7))) by (child_at G e I C 2 false).
   enter J f i carry0 paid M;eapply (ReplayNodes.app J (act f e));[assumption|exact paid| |move_branch carry0 head|move_branch carry0 tail].
   pose proof(carry0 _ (C 0 _ _ eq_refl)) as dom;rewrite fact_rename in dom.
   match goal with t:derives J(tab _) |- _=>eapply (FormationWindow.recheck _ _ _ _ _ _ _ _ _ _ false _ (and_left _ _ _ t));[model_of t|room_of t| |exact dom] end.
   eapply WindowPrices.fit;[exact(and_left _ _ _ paid)|field_price paid].
 - enter J f i carry0 paid M. eapply Rows.nil_args;[match goal with t:derives J(tab _) |- _=>model_of t end|
   match goal with t:derives J(tab _) |- _=>room_of t end|fields_fit paid].
 - assert(head:derives G(branch true e [Var 0;Var 1;Var 2;Var 3;Var 5](Var 5))) by (child_at G e I C 0 true).
   assert(tail:derives G(branch false e [Var 0;Var 1;Var 2;Var 4;Var 6](Var 6))) by (child_at G e I C 1 false).
   enter J f i carry0 paid M;eapply (ReplayNodes.cons J (act f e));[assumption|exact paid|move_branch carry0 head|move_branch carry0 tail].
Qed.
Definition parameters V H R m W T B:=with_fields[V;H;R;m;W;T;B](fun _=>Zero).
Definition width B:=ArithmeticTermTowerBounds.iterate 500(limit B).
Theorem same_witness G V H R m W T B b a E t q d (old:derives G(ObservationProgram.model V R m H))
 (dest:derives G(ObservationProgram.model W R m T))(raw_room:derives G(Le m B))(room:derives G(Le(width B)W))
 (F:Rows.fits G B[a;E;t;q;d])(P:derives G(row V H(Views.op false b)[a;E;t;q;d])):
 derives G(row W T(Views.op false b)[a;E;t;q;d]).
Proof.
 pose(e:=parameters V H R m W T B).
 assert(bg:derives G(subst_formula e(tab Var))) by (rewrite tab_sub;exact(and_intro _ _ _ old (and_intro _ _ _ dest (and_intro _ _ _ raw_room room)))).
 pose proof(RowInduction.run true false (tab Var) query WindowPrices.small cases G e b [a;E;t;q;d] eq_refl old bg P) as h.
 rewrite at_fields in h;eapply(read _ b e _ _ _ _ _ Zero);[exact h|].
 apply and_intro.
 - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|exact(Rows.field_at _ _ _ 4 F)].
 - unfold points;cbn[fold_right];repeat first[apply and_intro|apply eq_reflexivity|apply small_input;first[exact(Rows.field_at _ _ _ 0 F)|
 exact(Rows.field_at _ _ _ 1 F)|exact(Rows.field_at _ _ _ 2 F)|exact(Rows.field_at _ _ _ 3 F)|exact(Rows.field_at _ _ _ 4 F)]].
Qed.
Print Assumptions same_witness.
