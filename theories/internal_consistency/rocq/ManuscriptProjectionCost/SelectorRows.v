(** Rebuild the selector path with its literal signed code exposed. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticOrderDeductions.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSelectorEvaluation AgreementSelectorBeta AgreementSelectorTails AgreementSelectorPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
From AgreementIntegration Require Import AgreementChurchSelector.
From ManuscriptProjectionCost Require SelectorKey.
Definition exposed {G V K W j op n s t} (p:paid G V K W j op n s t):paid G V K W j op n s t:=
 existT _ (projT1 p)(fst(projT2 p),snd(projT2 p)).
Definition left G W R V K n max M space j s t a le h sc:=
 operator G W R V K n max M space j s t a le(exposed h)sc.
Definition reduce G W R V K n max M space j s t le h:=
 single G W R V K n max M space j s t le(exposed h).
Definition compose G W R V K n max M space i j s t u le l r:=
 join G W R V K n max M space i j s t u le(exposed l)(exposed r).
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
Theorem written:derives G(row V K n(SelectorKey.key f a b xs ys x y)
 (ap(pi_code a b xs ys)(selector f))(result f a b x y)).
Proof.
 pose(first:=AgreementChurchSelector.first G B S W R V K n a b xs ys x y f small large M le sub_room room base X Y tuple_scope head0).
 pose(betas0:=AgreementChurchSelector.betas0 G B S W R V K n a b xs f small large M le sub_room room num arg0 head0 head1 head2 head3 head4).
 pose(betas1:=AgreementChurchSelector.betas1 G B S W R V K n a b xs f small large M le sub_room room num arg1 head0 head1 head2 head3 head4).
 pose(betas2:=AgreementChurchSelector.betas2 G B S W R V K n a b xs f small large M le sub_room room num arg2 head0 head1 head2 head3 head4).
 pose(betas3:=AgreementChurchSelector.betas3 G B S W R V K n a b xs x f small large M le sub_room room num X arg3 head0 head1 head2 head3 head4).
 pose(betas4:=AgreementChurchSelector.betas4 G B S W R V K n a b xs x y f small large M le sub_room room num X arg4 head0 head1 head2 head3 head4).
 pose(s0:=reduce G W R V K n 11 M room 1 _ _ ltac:(lia) first).
 pose(push:=left G W R V K n 11 M room).
 pose(p1:=push 1 _ _ _ ltac:(lia) betas0 (AgreementChurchSelector.carry G B S W R n small large le _ arg1)).
 pose(p2:=push 2 _ _ _ ltac:(lia) p1 (AgreementChurchSelector.carry G B S W R n small large le _ arg2)).
 pose(p3:=push 3 _ _ _ ltac:(lia) p2 (AgreementChurchSelector.carry G B S W R n small large le _ arg3)).
 pose(p4:=push 4 _ _ _ ltac:(lia) p3 (AgreementChurchSelector.carry G B S W R n small large le _ arg4)).
 pose(one:=reduce G W R V K n 11 M room).
 pose(s1:=one 5 _ _ ltac:(lia) p4).
 pose(q1:=push 1 _ _ _ ltac:(lia) betas1 (AgreementChurchSelector.carry G B S W R n small large le _ arg2)).
 pose(q2:=push 2 _ _ _ ltac:(lia) q1 (AgreementChurchSelector.carry G B S W R n small large le _ arg3)).
 pose(q3:=push 3 _ _ _ ltac:(lia) q2 (AgreementChurchSelector.carry G B S W R n small large le _ arg4)).
 pose(s2:=one 4 _ _ ltac:(lia) q3).
 pose(r1:=push 1 _ _ _ ltac:(lia) betas2 (AgreementChurchSelector.carry G B S W R n small large le _ arg3)).
 pose(r2:=push 2 _ _ _ ltac:(lia) r1 (AgreementChurchSelector.carry G B S W R n small large le _ arg4)).
 pose(s3:=one 3 _ _ ltac:(lia) r2).
 pose(t1:=push 1 _ _ _ ltac:(lia) betas3 (AgreementChurchSelector.carry G B S W R n small large le _ arg4)).
 pose(s4:=one 2 _ _ ltac:(lia) t1).
 pose(s5:=one 1 _ _ ltac:(lia) betas4).
 pose(tie:=compose G W R V K n 11 M room).
 pose(j1:=tie 2 6 _ _ _ ltac:(cbn;lia) s0 s1).
 pose(j2:=tie 7 5 _ _ _ ltac:(cbn;lia) j1 s2).
 pose(j3:=tie 8 4 _ _ _ ltac:(cbn;lia) j2 s3).
 pose(j4:=tie 9 3 _ _ _ ltac:(cbn;lia) j3 s4).
 pose(endpath:=tie 10 2 _ _ _ ltac:(cbn;lia) j4 s5).
 exact(fst(projT2 endpath)).
Qed.
End Read.
Print Assumptions written.
