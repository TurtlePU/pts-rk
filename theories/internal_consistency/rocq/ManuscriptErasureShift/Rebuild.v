(** Raw shifts of the complete source node and its Church erasure from the
    shifts of the physical registers. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCallTowerHeights ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureShift Require Export Written Plan.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition arcs G a s x k (w:env):=forall i j,nth_error(jobs s x k)i=Some j->derives G(graph(a 6)(a 7)(cut j)(left j)(w i)).
Definition slots s (x:env) k (w:env) i:=if i =? 19 then k else if i <? 13 then
 if i <? arity(rule s) then x i else Zero else if i-13 <? length(jobs s x k) then w(i-13) else Zero.
Lemma field_room G a s x k i j(B:regs_fit G a s x)(hit:nth_error(jobs s x k)i=Some j):derives G(Le(left j)(a 0)).
Proof. destruct s;destruct i as [|[|[|[|[|[|i]]]]]];cbn[jobs nth_error] in hit;try discriminate;try(destruct i;discriminate);
 injection hit as <-;apply B;cbv;lia. Qed.
Lemma small G a s x k w(F:derives G(funded a))(B:regs_fit G a s x)(K:derives G(Le k(x 0)))(P:arcs G a s x k w):
 Workspace.small G(slots s x k w)(regs(a 0)).
Proof.
 intro i;unfold slots;destruct(i=?19);[apply original_reg;eapply transitive;[exact K|apply B;destruct s;cbv;lia]|].
 destruct(i<?13);[destruct(i<?arity(rule s))eqn:c;[apply original_reg,B,Nat.ltb_lt,c|apply zero]|].
 destruct(i-13<?length(jobs s x k))eqn:c;[|apply zero].
 apply Nat.ltb_lt in c;destruct(nth_error(jobs s x k)(i-13))as[j|]eqn:h;[|apply nth_error_None in h;lia].
 exact(shifted_reg _ _ _ _ _ (base _ _ F)(field_room _ _ _ _ _ _ _ B h)(P _ _ h)).
Qed.
Definition target s (x w:env):=let n:=Succ(x 0)in fun i=>nth i(match s with
 |esort=>[n;x 1;x 2;x 3]|evar=>[n;x 1;x 2]
 |epi=>[n;x 1;x 2;w 0;w 1;x 5;x 6;x 7;x 8;w 2;w 3;w 4;w 5]
 |elam|eapp=>[n;w 0;w 1;w 2;w 3]end)Zero.
Definition out G a s x k w:= (derives G(graph(a 6)(a 7)k(full s x)(full s(target s x w)))*
 derives G(graph(a 6)(a 7)k(ErasureFunctionViews.raw s x)(ErasureFunctionViews.raw s(target s x w))))%type.
Local Ltac cost:=vm_compute;lia.
Local Ltac head_cost:=
 unfold Written.fit;rewrite ArithmeticCallTowerHeights.call_height;cbn [map fold_right];
 unfold prod,TypingProgram.tuple,ap,lam,sort,var,dummy,binary,unary;
 repeat rewrite ArithmeticCallTowerHeights.pair_height_exact;vm_compute;lia.
Lemma row_literal X P v k s t:row X P v k s t=graph X P(subst_term v k)(subst_term v s)(subst_term v t).
Proof. reflexivity. Qed.
Local Opaque Written.row.
Local Ltac syntax M sm room p arcs0 orig nums:=
 lazymatch goal with
 | |-derives _ (row _ _ _ ?k (ap ?s ?t) (ap ?x ?y))=>apply(Written.node _ _ _ _ p M sm room ArithmeticBinaryConstructors.AppNode k s t x y);[head_cost|syntax M sm room p arcs0 orig nums|syntax M sm room p arcs0 orig nums]
 | |-derives _ (row _ _ _ ?k (lam ?s ?t) (lam ?x ?y))=>apply(Written.node _ _ _ _ p M sm room ArithmeticBinaryConstructors.LamNode k s t x y);[head_cost|syntax M sm room p arcs0 orig nums|syntax M sm room p arcs0 orig nums]
 | |-derives _ (row _ _ _ ?k (binary TPi ?s ?t) (binary TPi ?x ?y))=>apply(Written.node _ _ _ _ p M sm room ArithmeticBinaryConstructors.PiNode k s t x y);[head_cost|syntax M sm room p arcs0 orig nums|syntax M sm room p arcs0 orig nums]
 | |-derives _ (row _ _ _ _ (var(nc 0)) _)=>eapply(Written.leaf _ _ _ _ p M sm room true);[head_cost|exact(nums 0 ltac:(cost))|apply ArithmeticSuccessorDeductions.successor_monotone,zero]
 | |-derives _ (row _ _ _ _ (Var _) _)=>first[exact(arcs0 0 _ eq_refl)|exact(arcs0 1 _ eq_refl)|exact(arcs0 2 _ eq_refl)|exact(arcs0 3 _ eq_refl)|exact(arcs0 4 _ eq_refl)|exact(arcs0 5 _ eq_refl)]
 | _=>eapply(Written.leaf _ _ _ _ p M sm room false);[head_cost|first[exact(orig 0 _ _ eq_refl)|exact(orig 1 _ _ eq_refl)|exact(orig 2 _ _ eq_refl)|exact(orig 3 _ _ eq_refl)|exact(nums 0 ltac:(cost))|exact(nums 1 ltac:(cost))|exact(nums 2 ltac:(cost))|exact(nums 3 ltac:(cost))]|apply eq_reflexivity]
 end.
Local Ltac specialize_row d:=
 rewrite row_literal in d;unfold prod,pi_code,universe,TypingProgram.tuple,ap,lam,var,sort,dummy in d;
 repeat first[rewrite ArithmeticContextInsertionSyntax.binary_subst in d|rewrite ArithmeticTypedVariable.unary_subst in d|rewrite TypingRows.nat_sub in d];exact d.
Theorem graphs G a s x k w (F:derives G(funded a))(B:regs_fit G a s x)(K:derives G(Le k(x 0)))(P:arcs G a s x k w)
 (S:sites G(a 0)(a 3)(Succ(a 2))(a 1)s x)(nonvar:s<>evar):out G a s x k w.
Proof.
 pose(p:=slots s x k w);pose(sm:=small _ _ _ _ _ _ F B K P);pose(M:=shift_raw _ _ (base _ _ F));pose(room:=shift_ctor_room _ _ (base _ _ F)).
 assert(num:forall j c i,nth_error(original(rule s)x)j=Some(Natural,[c;i])->derives G(ShiftFrame.raw(a 6)(a 7)Natural[c;i]))
 by(intros j c i h;exact(old_shift _ _ _ _ F(snd S j _ _ h))).
 pose(ds:=fun j=>shift_digit G a j F).
 destruct s;try contradiction;split.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(sort(Var 1))(sort(Var 1)))).
   { syntax M sm room p P num ds. } specialize_row d.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(universe(Var 3))(universe(Var 3)))).
   { unfold universe,TypingProgram.tuple;syntax M sm room p P num ds. } specialize_row d.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(prod(Var 1)(Var 2)(Var 3)(Var 4))(prod(Var 1)(Var 2)(Var 13)(Var 14)))).
   { unfold prod;syntax M sm room p P num ds. } specialize_row d.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(pi_code(Var 7)(Var 8)(Var 11)(Var 12))(pi_code(Var 7)(Var 8)(Var 17)(Var 18)))).
   { unfold pi_code,TypingProgram.tuple;syntax M sm room p P num ds. } specialize_row d.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(lam(Var 1)(Var 2))(lam(Var 13)(Var 14)))).
   { syntax M sm room p P num ds. } specialize_row d.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(lam dummy(Var 4))(lam dummy(Var 16)))).
   { syntax M sm room p P num ds. } specialize_row d.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(ap(Var 1)(Var 2))(ap(Var 13)(Var 14)))).
   { syntax M sm room p P num ds. } specialize_row d.
 - assert(d:derives G(row (a 6)(a 7) p(Var 19)(ap(Var 3)(Var 4))(ap(Var 15)(Var 16)))).
   { syntax M sm room p P num ds. } specialize_row d.
Qed.
Lemma family G a x k w (F:derives G(funded a))(B:regs_fit G a epi x)(K:derives G(Le k(x 0)))(P:arcs G a epi x k w):
 derives G(graph(a 6)(a 7)k(lam dummy(x 10))(lam dummy(w 3))).
Proof. pose(p:=slots epi x k w);pose(sm:=small _ _ _ _ _ _ F B K P);pose(M:=shift_raw _ _ (base _ _ F));pose(room:=shift_ctor_room _ _ (base _ _ F)).
 change(derives G(row (a 6)(a 7) p(Var 19)(lam dummy(Var 10))(lam dummy(Var 16)))).
 eapply(Written.node _ _ _ _ p M sm room ArithmeticBinaryConstructors.LamNode);[head_cost| |exact(P 3 _ eq_refl)].
 eapply(Written.leaf _ _ _ _ p M sm room false);[head_cost|exact(shift_digit _ _ 2 F ltac:(cost))|apply eq_reflexivity].
Qed.
Print Assumptions graphs.
