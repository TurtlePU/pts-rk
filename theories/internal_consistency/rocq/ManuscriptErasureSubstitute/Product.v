(** The two real Shift squares inside erase_pi. First reabstract the
    transformed family with its dummy annotation, then lift substitution
    across the additional binder of the physical Church tuple. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSubstitutionLower ArithmeticSubstitutionTransportCarrier
 ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticModelCarrier.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureSubstitute Require Import RawWrites Tuple.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Definition lambda_slots k w v b b' i:=nth i[k;w;v;b;b']Zero.
Lemma family G B T k w v b b' D (small:derives G(model B T(Succ B)))(regs:Workspace.small G(lambda_slots k w v b b')D)
 (room:derives G(Le(Workspace.price D)B))(cw:derives G(original B T Code[w]))(d:derives G(original B T Natural[nc 2;Succ(Succ Zero)]))
 (link:derives G(shifted B T w v))(body:derives G(sub B T(Succ k)v b b')):
 derives G(sub B T k w(lam dummy b)(lam dummy b')).
Proof.
 pose(p:=lambda_slots k w v b b').
 change(derives G(written B T p(Var 0)(Var 1)(lam dummy(Var 3))(lam dummy(Var 4)))).
 eapply(abstraction G B T D p small regs room _ _ (Var 2));[vm_compute;lia|exact link| |exact body].
 eapply(sort_copy G B T D p small regs room);[vm_compute;lia|exact cw|exact d].
Qed.
Section Product.
Variables (G:list formula)(B T V P Z S W R:term).
Context (base:derives G(model B T(Succ B)))(scopes:derives G(model V P(Succ V)))(shifts:derives G(model Z S(Succ Z)))(raw:derives G(model W R(Succ W)))
 (cv:derives G(Le(ArithmeticScopeCarrier.scope_limit B)V))(cz:derives G(Le(ArithmeticShiftEnvelopes.limit V)Z))
 (cw:derives G(Le(ArithmeticSubstitutionTransportCarrier.limit Z)W)).
Variables (n k w v a b a' b' x y x' y' h j dh dj D F:term).
Context (kn:derives G(Le k n))(sw:derives G(scoped V P n w))
 (sa:derives G(scoped B T(Succ n)a))(sb:derives G(scoped B T(Succ n)(lam dummy b)))
 (link:derives G(shifted Z S w v))
 (xa:derives G(shifted Z S a x))(xa':derives G(shifted Z S a' x'))
 (yb:derives G(shifted Z S(lam dummy b)y))(yb':derives G(shifted Z S(lam dummy b')y'))
 (a_sub:derives G(sub B T k w a a'))(b_sub:derives G(sub B T(Succ k)v b b')).
Theorem substitutions
 (bregs:Workspace.small G(lambda_slots k w v b b')D)(broom:derives G(Le(Workspace.price D)B))
 (bl:derives G(shifted B T w v))(bc:derives G(original B T Code[w]))(bd:derives G(original B T Natural[nc 2;Succ(Succ Zero)])):
 derives G(And(sub W R(Succ k)v x x')(sub W R(Succ k)v y y')).
Proof.
 pose(c:=family _ _ _ _ _ _ _ _ _ base bregs broom bc bd bl b_sub).
 pose(lift:=ArithmeticSubstitutionLower.substitute_transport G B T V P Z S W R n k Zero w v).
 apply and_intro;[exact(lift a a' x' x base scopes shifts raw cv cz cw (zero _ _) kn sa sw link a_sub xa' xa)|
 exact(lift (lam dummy b)(lam dummy b') y' y base scopes shifts raw cv cz cw (zero _ _)kn sb sw link c yb' yb)].
Qed.
Theorem church
 (bregs:Workspace.small G(lambda_slots k w v b b')D)(broom:derives G(Le(Workspace.price D)B))
 (bl:derives G(shifted B T w v))(bc:derives G(original B T Code[w]))(bd:derives G(original B T Natural[nc 2;Succ(Succ Zero)]))
 (pay:Workspace.small G(Tuple.slots k w v(nc 0)h j x y x' y')F)(wroom:derives G(Le(Workspace.price F)W))
 (zw:derives G(Le Z W))(bw:derives G(Le B W))(vc:derives G(original W R Code[v]))
 (zero_code:derives G(original W R Natural[nc 0;Zero]))(nh:derives G(original W R Natural[h;dh]))(nj:derives G(original W R Natural[j;dj])):
 derives G(sub W R k w(pi_code h j x y)(pi_code h j x' y')).
Proof.
 pose(pair:=substitutions bregs broom bl bc bd).
 pose(copy:=ArithmeticModelCarrier.original_fact G B W T R).
 exact(Tuple.transport G W R F k w v (nc 0)h j x y x' y' Zero dh dj raw pay wroom
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ zw shifts raw link)(copy _ _ bw base raw bc)vc zero_code(copy _ _ bw base raw bd)
 zero_code nh nj (and_left _ _ _ pair)(and_right _ _ _ pair)).
Qed.
End Product.
Print Assumptions church.
