(** The physical six beta certificates of a five-field Church selector.
    No register of a projection scratch table occurs in this term. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From AgreementIntegration Require Import AgreementSelectorEvaluation AgreementChurchSelector AgreementSelectorBeta AgreementSelectorTails AgreementSelectorScope.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Definition push e u:=binary SAppLeft e u.
Definition one:=unary EReduce.
Definition join:=binary ETrans.
Definition key f a b xs ys x y:=
 let leaf:=ticket dummy in
 let e0:=one(leaf(pi_body a b xs ys)(selector f)) in
 let e1:=one(push(push(push(push(leaf(h0 f)(sort(nc 0)))(sort a))(sort b))x)y) in
 let e2:=one(push(push(push(leaf(h1 f)(sort a))(sort b))x)y) in
 let e3:=one(push(push(leaf(h2 f a)(sort b))x)y) in
 let e4:=one(push(leaf(h3 f a b)x)y) in
 let e5:=one(leaf(h4 f a b xs)y) in
 join(join(join(join(join e0 e1)e2)e3)e4)e5.
Lemma key_sub f a b xs ys x y g:st g(key f a b xs ys x y)=
 key f(st g a)(st g b)(st g xs)(st g ys)(st g x)(st g y).
Proof.
 destruct f;unfold key,join,one,push,ticket,h0,h1,h2,h3,h4,selector,idx,sel,pi_body,spine;
 cbn [dots];unfold dummy,sort,lam,var,ap,nc;
 repeat first[rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|
 rewrite ArithmeticCallSyntax.pair_subst|rewrite AgreementSelectorScope.subst_lit];reflexivity.
Qed.
Definition regs a b xs ys x y i:=nth i [a;b;xs;ys;x;y]Zero.
Definition template f:=key f(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5).
Inductive shell:=slot(i:nat)|digit(i:nat)|pair(l r:shell).
Fixpoint value s (v:nat->term):=match s with slot i=>v i|digit i=>ArithmeticTreeCodes.numeral i
 |pair l r=>pair_term(value l v)(value r v)end.
Fixpoint charge s:=match s with slot _=>0|digit i=>i|pair l r=>S(Nat.max(charge l)(charge r))end.
Local Ltac quote t:=lazymatch t with
 |Var ?i=>constr:(slot i)
 |ArithmeticTreeCodes.numeral ?i=>constr:(digit i)
 |nc ?i=>let c:=eval vm_compute in (StructuralCodes.encode_nat i) in
   let x:=eval cbv beta iota delta[literal ArithmeticTreeCodes.tag_number] in (literal c) in quote x
 |pair_term ?l ?r=>let a:=quote l in let b:=quote r in constr:(pair a b)
 end.
Definition shape(f:field_id):shell.
Proof.
 destruct f.
 - let t:=eval cbv beta iota zeta delta[template key join one push ticket h0 h1 h2 h3 h4 idx selector sel pi_body spine dots dummy sort lam var ap unary binary atom ArithmeticTreeCodes.tag_number] in (template first_grade) in let q:=quote t in exact q.
 - let t:=eval cbv beta iota zeta delta[template key join one push ticket h0 h1 h2 h3 h4 idx selector sel pi_body spine dots dummy sort lam var ap unary binary atom ArithmeticTreeCodes.tag_number] in (template second_grade) in let q:=quote t in exact q.
 - let t:=eval cbv beta iota zeta delta[template key join one push ticket h0 h1 h2 h3 h4 idx selector sel pi_body spine dots dummy sort lam var ap unary binary atom ArithmeticTreeCodes.tag_number] in (template domain) in let q:=quote t in exact q.
 - let t:=eval cbv beta iota zeta delta[template key join one push ticket h0 h1 h2 h3 h4 idx selector sel pi_body spine dots dummy sort lam var ap unary binary atom ArithmeticTreeCodes.tag_number] in (template codomain) in let q:=quote t in exact q.
Defined.
Lemma represented f v:value(shape f)v=key f(v 0)(v 1)(v 2)(v 3)(v 4)(v 5).
Proof. destruct f;reflexivity. Qed.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalTotality ArithmeticNumeralDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds.
From ManuscriptArithmeticDecoration Require Storage.
Local Abbreviation num:=ArithmeticTreeCodes.numeral.
Lemma component G i j z x (le:i<=j)(h:derives G(Storage.paid(Add(num i)z)x)):
 derives G(Storage.paid(Add(num j)z)x).
Proof. eapply Storage.grow;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticNumeralDeductions.order,le|exact h]. Qed.
Lemma paid_tree G s v z (fit:forall i,derives G(Le(v i)z)):
 derives G(Storage.paid(Add(num(charge s))z)(value s v)).
Proof.
 induction s as [i|i|l hl r hr];cbn [charge value].
 - apply Storage.raw;eapply transitive;[apply fit|apply ArithmeticDigitBounds.extend_left].
 - apply Storage.raw,ArithmeticAdditionCancellation.extend_right.
 - set(m:=Nat.max(charge l)(charge r)).
   eapply (Storage.grow G (Succ(Add(num m)z)));[eapply left_equality;[exact(ArithmeticSuccessorDeductions.left_successor G(num m)z)|apply reflexive]|].
   eapply ArithmeticCallEnvelope.enlarge;[apply Storage.advance|].
   eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|].
   apply ArithmeticPairEnvelope.pair_envelope;[exact(component _ _ m _ _ (Nat.le_max_l _ _) hl)|exact(component _ _ m _ _ (Nat.le_max_r _ _) hr)].
Qed.
Lemma prices G f v z(fit:forall i,derives G(Le(v i)z)):
 derives G(Le(key f(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))(ArithmeticTermTowerBounds.iterate 128 z)).
Proof.
 rewrite <-represented;pose(p:=paid_tree G(shape f)v z fit).
 eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact p]|].
 pose proof(ArithmeticTermTowerBounds.expression_bound (Exp (Storage.exponent (Add (num (charge (shape f))) (Var 0)))) G(fun _=>z)z(fun _=>reflexive _ _)) as fee.
 unfold Storage.exponent in fee;cbn [subst_term] in fee;rewrite ArithmeticNaturalTotality.ambient_subst in fee;cbn [subst_term] in fee;rewrite ArithmeticCallSyntax.numeral_subst in fee.
 eapply transitive;[exact fee|apply ArithmeticTermTowerBounds.height_monotone;destruct f;vm_compute;lia].
Qed.
Print Assumptions prices.
