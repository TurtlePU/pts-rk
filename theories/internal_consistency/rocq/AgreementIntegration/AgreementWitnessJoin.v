(** The code of an opened shifted lambda is an arithmetic witness. Neither
    its syntax fields nor the signed certificates need an external choice. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From AgreementIntegration Require Import AgreementSymbolicProjection AgreementApplicationResult AgreementApplicationBudget
 AgreementApplication AgreementProjectedRows AgreementSelectorStep AgreementSelectorPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition read G V H n s t Z (proof:derives G(witness V H n s t))
 (go:forall J f e,moves G J f->derives J(row(rn f V)(rn f H)(rn f n)e(rn f s)(rn f t))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact proof|];apply(go _ S (Var 0));[intros F h;apply under,renaming,h|eapply and_right;apply here]. Qed.
Definition sandwich G V K L Q R m n s t u v
 (M:derives G(TypingProgram.model V R m K))(N:derives G(TypingProgram.model L R m Q))(room:derives G(Le(tier 3 V)L))
 (a:derives G(witness V K n s u))(b:derives G(witness V K n s t))(c:derives G(witness V K n t v)):
 derives G(witness L Q n u v).
Proof.
 eapply(read _ _ _ _ _ _ _ a);intros J f ea mf A;rewrite witness_ren.
 pose proof(mf _ b)as b1;pose proof(mf _ c)as c1;rewrite witness_ren in b1,c1.
 pose proof(mf _ M)as m1;pose proof(mf _ N)as n1;rewrite model_ren in m1,n1.
 pose proof(mf _ room)as rr;cbn [rename_formula] in rr;rewrite tier_ren in rr.
 eapply(read _ _ _ _ _ _ _ b1);intros J2 g eb mg B;rewrite witness_ren.
 pose proof(mg _ c1)as c2;rewrite witness_ren in c2;pose proof(mg _ A)as a2;rewrite row_ren in a2.
 pose proof(mg _ m1)as m2;pose proof(mg _ n1)as n2;rewrite model_ren in m2,n2.
 pose proof(mg _ rr)as rr2;cbn [rename_formula] in rr2;rewrite tier_ren in rr2.
 eapply(read _ _ _ _ _ _ _ c2);intros J3 k ec mk C;rewrite witness_ren.
 pose proof(mk _ a2)as a3;pose proof(mk _ B)as b3;rewrite row_ren in a3,b3.
 pose proof(mk _ m2)as m3;pose proof(mk _ n2)as n3;rewrite model_ren in m3,n3.
 pose proof(mk _ rr2)as rr3;cbn [rename_formula] in rr3;rewrite tier_ren in rr3.
 eapply middle;[exact m3|exact n3|exact rr3|exact a3|exact b3|exact C].
Qed.
Definition lift_application G S H R W V K side n s t
 (old:derives G(TypingProgram.model S R(Succ W)H))(out:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(le:derives G(Le S V))(base:derives G(Le(Workspace.price(Add S side))W))
 (space:derives G(Le(receiver(capacity(Workspace.price(Add S side))S))V))(sc:derives G(scope R W n side))
 (p:derives G(witness S H n s t)):derives G(witness V K n(ap s side)(ap t side)).
Proof.
 eapply(read _ _ _ _ _ _ _ p);intros J f e mv P;rewrite witness_ren.
 pose proof(mv _ old)as o;pose proof(mv _ out)as m;rewrite model_ren in o,m.
 pose proof(mv _ raw)as r;rewrite model_rename in r.
 pose proof(mv _ base)as B;pose proof(mv _ space)as S';cbn [rename_formula] in B,S';rewrite receiver_ren,cap_ren in S';rewrite price_ren in B,S'.
 pose proof(mv _ sc)as sc';unfold scope in sc';rewrite fact_rename in sc'.
 pose(d:=congruence J false _ _ _ _ _ _ _ _ _ _ _ o m r (mv _ le) B S' P sc').
 eapply(take _ _ _ _ _ _ _ _ _ d);intros I g w mg F T;rewrite witness_ren.
 apply (seal _ _ _ _ w);unfold ap;rewrite !ArithmeticBinaryConstructors.binary_rename;exact T.
Qed.
Print Assumptions lift_application.
