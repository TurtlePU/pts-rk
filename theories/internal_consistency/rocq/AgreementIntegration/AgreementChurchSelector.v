(** All four physical Church selectors. The six beta steps use the original
    substitution constructor. The five operator contexts and all intervening
    signed compositions are stored in one paid six-rule receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticOrderDeductions.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSelectorEvaluation AgreementSelectorBeta AgreementSelectorTails AgreementSelectorPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Inductive field_id:=first_grade|second_grade|domain|codomain.
Definition idx f:=match f with first_grade=>3|second_grade=>2|domain=>1|codomain=>0 end.
Definition h0 f:=sel 4(idx f).
Definition h1 f:=sel 3(idx f).
Definition h2 f a:=match f with first_grade=>dots 2(sort a)|_=>sel 2(idx f)end.
Definition h3 f a b:=match f with first_grade=>dots 1(sort a)|second_grade=>dots 1(sort b)|_=>sel 1(idx f)end.
Definition h4 f a b xs:=match f with first_grade=>sort a|second_grade=>sort b|domain=>xs|codomain=>sel 0 0 end.
Definition result f a b x y:=match f with first_grade=>sort a|second_grade=>sort b|domain=>x|codomain=>y end.
Definition selector f:=sel 5(idx f).
Section Read.
Variables (G:list formula)(B S W R V K n a b xs ys x y:term)(f:field_id).
Context (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))(M:derives G(TypingProgram.model V R(Succ W)K))
 (le:derives G(Le B W))(sub_room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))
 (room:derives G(Le(tier 11 W)V))(base:derives G(Le(scope_width 1)W))
 (num:derives G(natrow R W(idx f)))(X:derives G(lift R W x xs))(Y:derives G(lift R W y ys)).
Local Definition raw t:=scope S B n t.
Context (tuple_scope:derives G(raw(pi_code a b xs ys)))
 (arg0:derives G(raw(sort(nc 0))))(arg1:derives G(raw(sort a)))(arg2:derives G(raw(sort b)))(arg3:derives G(raw x))(arg4:derives G(raw y))
 (head0:derives G(raw(selector f)))(head1:derives G(raw(lam dummy(h1 f))))(head2:derives G(raw(lam dummy(h2 f a))))
 (head3:derives G(raw(lam dummy(h3 f a b))))(head4:derives G(raw(lam dummy(h4 f a b xs)))).
Local Definition carry t (sc:derives G(raw t)):=ArithmeticModelCarrier.original_fact G B W S R Scope[n;t] le small large sc.
Local Definition pay1:=ArithmeticOrderDeductions.transitive _ _ _ _ (tiers G W 1 11 ltac:(lia)) room.
Local Definition beta_at s u v (sc:derives G(raw(lam dummy s)))(sa:derives G(raw u))(d:determines G R W Zero u s v):=
 begin_beta G V K W n dummy s u v (beta _ _ _ _ _ _ _ _ _ _ _ _ small large M le sub_room pay1 sc sa d).
Local Definition first:=begin_beta G V K W n dummy (pi_body a b xs ys)(selector f)
 (spine(selector f)(sort(nc 0))(sort a)(sort b)x y)
 (tuple_open _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ small large M le sub_room pay1 base tuple_scope head0 X Y).
Local Definition betas0:paid G V K W 1 Context n(ap(selector f)(sort(nc 0)))(lam dummy(h1 f)).
Proof. eapply beta_at;[exact head0|exact arg0|]. apply(ignored 4 _ _ _ 0 _ (idx f));[destruct f;simpl;lia|exact large|exact num]. Defined.
Local Definition betas1:paid G V K W 1 Context n(ap(lam dummy(h1 f))(sort a))(lam dummy(h2 f a)).
Proof. eapply beta_at;[exact head1|exact arg1|]. destruct f;[apply(choose_sort 3 _ _ _ 0 _ 3)|apply(ignored 3 _ _ _ 0 _ 2)|apply(ignored 3 _ _ _ 0 _ 1)|apply(ignored 3 _ _ _ 0 _ 0)];first[exact large|exact num|lia]. Defined.
Local Definition betas2:paid G V K W 1 Context n(ap(lam dummy(h2 f a))(sort b))(lam dummy(h3 f a b)).
Proof. eapply beta_at;[exact head2|exact arg2|]. destruct f;[apply(constant 2)|apply(choose_sort 2 _ _ _ 0 _ 2)|apply(ignored 2 _ _ _ 0 _ 1)|apply(ignored 2 _ _ _ 0 _ 0)];first[exact large|exact num|lia]. Defined.
Local Definition betas3:paid G V K W 1 Context n(ap(lam dummy(h3 f a b))x)(lam dummy(h4 f a b xs)).
Proof. eapply beta_at;[exact head3|exact arg3|]. destruct f;[apply(constant 1)|apply(constant 1)|apply choose_domain|apply(ignored 1 _ _ _ 0 _ 0)];first[exact large|exact num|exact X|lia]. Defined.
Local Definition betas4:paid G V K W 1 Context n(ap(lam dummy(h4 f a b xs))y)(result f a b x y).
Proof. eapply beta_at;[exact head4|exact arg4|]. destruct f;[apply sort_map|apply sort_map|eapply shifted_map|apply selected_map];first[exact large|exact X|exact num]. Defined.
Theorem projection:paid G V K W 11 Tree n(ap(pi_code a b xs ys)(selector f))(result f a b x y).
Proof.
 pose(s0:=single G W R V K n 11 M room 1 _ _ ltac:(lia) first).
 pose(push:=operator G W R V K n 11 M room).
 pose(p1:=push 1 _ _ _ ltac:(lia) betas0 (carry _ arg1)).
 pose(p2:=push 2 _ _ _ ltac:(lia) p1 (carry _ arg2)).
 pose(p3:=push 3 _ _ _ ltac:(lia) p2 (carry _ arg3)).
 pose(p4:=push 4 _ _ _ ltac:(lia) p3 (carry _ arg4)).
 pose(one:=single G W R V K n 11 M room).
 pose(s1:=one 5 _ _ ltac:(lia) p4).
 pose(q1:=push 1 _ _ _ ltac:(lia) betas1 (carry _ arg2)).
 pose(q2:=push 2 _ _ _ ltac:(lia) q1 (carry _ arg3)).
 pose(q3:=push 3 _ _ _ ltac:(lia) q2 (carry _ arg4)).
 pose(s2:=one 4 _ _ ltac:(lia) q3).
 pose(r1:=push 1 _ _ _ ltac:(lia) betas2 (carry _ arg3)).
 pose(r2:=push 2 _ _ _ ltac:(lia) r1 (carry _ arg4)).
 pose(s3:=one 3 _ _ ltac:(lia) r2).
 pose(t1:=push 1 _ _ _ ltac:(lia) betas3 (carry _ arg4)).
 pose(s4:=one 2 _ _ ltac:(lia) t1).
 pose(s5:=one 1 _ _ ltac:(lia) betas4).
 pose(tie:=join G W R V K n 11 M room).
 pose(j1:=tie 2 6 _ _ _ ltac:(cbn;lia) s0 s1).
 pose(j2:=tie 7 5 _ _ _ ltac:(cbn;lia) j1 s2).
 pose(j3:=tie 8 4 _ _ _ ltac:(cbn;lia) j2 s3).
 pose(j4:=tie 9 3 _ _ _ ltac:(cbn;lia) j3 s4).
 exact(tie 10 2 _ _ _ ltac:(cbn;lia) j4 s5).
Qed.
End Read.
Print Assumptions projection.
