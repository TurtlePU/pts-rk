(** Package a domain and its dependent codomain in a raw lambda. Its two
    erasure premises are precisely the two Code rows of product formation.
    The existing Code/Substitute theorem handles both depths in one call. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses ArithmeticFormulaActions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureLifting Require Compact Donor.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
From ManuscriptErasureScope Require Six.
From ManuscriptFixedSubstitute Require Endpoint.
From AgreementIntegration Require AgreementRebase.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPassDeletedRules Require LambdaWires.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term. Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation md W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition has V H n t:=BEx V(erases(sh V)(sh H)(sh n)(sh t)(Var 0)).
Definition pair V H n A B:=And(has V H n A)(has V H(Succ n)B).
Lemma has_ren V H n t f:rename_formula f(has V H n t)=has(rn f V)(rn f H)(rn f n)(rn f t).
Proof. unfold has,BEx;cbn[rename_formula];rewrite erases_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma pair_ren V H n A B f:rename_formula f(pair V H n A B)=pair(rn f V)(rn f H)(rn f n)(rn f A)(rn f B).
Proof. unfold pair;cbn[rename_formula];rewrite !has_ren;reflexivity. Qed.
Lemma put G V H n t y(d:derives G(erases V H n t y)):derives G(has V H n t).
Proof. apply(ex_intro _ _ y);unfold inst,erases;cbn[subst_formula];rewrite fact_subst;cbn[map subst_term replace_zero];
 rewrite !instantiate_shift_term;exact(and_intro _ _ _(Workspace.field _ _ _ _ _ 2 d)d). Qed.
Lemma read G V H n t Z(h:derives G(has V H n t))
 (use:forall J f,moves G J f->forall y,derives J(erases(rn f V)(rn f H)(rn f n)(rn f t)y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact h|];match goal with |-derives (?A::?J) _=>
 exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_right _ _ _(here J A)))end. Qed.
Lemma split G V H W R n A B y (M:derives G(six V H W R))(C:derives G(erases V H n(lam A B)y)):
 derives G(pair V H n A B).
Proof.
 pose(a:=fun i=>nth i[Zero;A;B]Zero).
 eapply(inspect_shape G V R(Succ W)H n elam a y _ M C).
 intros J f b m N T Y [kids raws];rewrite pair_ren.
 apply and_intro;[apply put with (y:=b 3)|apply put with (y:=b 4)].
 - eapply transport_input;[exact N|apply(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ T)|exact(kids 0 _ _ eq_refl)].
 - eapply transport_input;[exact(successor _ _ _ N)|apply(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ T)|exact(kids 1 _ _ eq_refl)].
Qed.
Definition bill n A B:=Donor.width(Add n(lam A B)).
Lemma bill_ren n A B f:rn f(bill n A B)=bill(rn f n)(rn f A)(rn f B).
Proof. unfold bill;rewrite Donor.width_ren;cbn[rn];rewrite LambdaWires.lam_ren;reflexivity. Qed.
Theorem unpack G V H W R U P T L n k u v A B b X Y
 (raw:derives G(md W R))(old:derives G(six V H W R))(kn:derives G(Le k n))
 (op:derives G(erases V H n u v))(family:derives G(erases V H(Succ n)(lam A B)b))
 (cut:derives G(RawWrites.sub W R k u(lam A B)(lam X Y)))
 (dst:derives G(md U P))(recv:derives G(six T L U P))(rawroom:derives G(Le(bill n X Y)U))(sixroom:derives G(Le(bill n X Y)T)):
 derives G(pair T L n X Y).
Proof.
 eapply(Endpoint.construct G(Add V W)V H W R n k u v(lam A B)b(lam X Y)_
 (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)raw old kn op family cut).
 intros J f R0 H0 y m raw0 six0 _ _ row;rewrite pair_ren.
 pose proof(m _ dst)as D;rewrite model_rename in D.
 pose proof(m _ recv)as M;rewrite model_ren in M.
 pose proof(m _ rawroom)as r;pose proof(m _ sixroom)as s;cbn[rename_formula]in r,s;rewrite bill_ren in r,s.
 rewrite LambdaWires.lam_ren in row.
 match type of row with derives _ (erases ?S ?K ?n0 ?t0 _) =>
 match type of raw0 with derives _ (model ?W0 ?P0 _) =>
 pose(e:=fun i=>nth i[S;K;W0;P0;Add n0 t0;rn f U;rn f P;rn f T;rn f L]Zero);
 pose(out:=Compact.same J e n0 t0 y(and_intro _ _ _ six0(and_intro _ _ _ raw0(and_intro _ _ _ D(and_intro _ _ _ M(and_intro _ _ _ r s)))))
 (reflexive _ _)row)
 end end.
 exact(split _ _ _ _ _ _ _ _ _ M(and_left _ _ _ out)).
Qed.
(** n,k,operand and erasure, old domain/family, new domain/family,
    raised operand, two old component erasures. *)
Definition source V H W R(a:env):=And(Le(a 1)(a 0))(And(erases V H(a 0)(a 2)(a 3))
 (And(erases V H(Succ(a 0))(a 4)(a 9))(And(erases V H(Succ(Succ(a 0)))(a 5)(a 10))
 (And(RawWrites.shifted W R(a 2)(a 8))(And(RawWrites.sub W R(a 1)(a 2)(a 4)(a 6))
 (RawWrites.sub W R(Succ(a 1))(a 8)(a 5)(a 7))))))).
Lemma source_ren V H W R a f:rename_formula f(source V H W R a)=source(rn f V)(rn f H)(rn f W)(rn f R)(act f a).
Proof. unfold source;cbn[rename_formula];rewrite !erases_ren,LambdaWires.shift_ren,!AnswerViews.sub_ren;reflexivity. Qed.
Local Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Lemma assemble G V H W R U P T L a S R0 H0
 (raw:derives G(md W R))(old:derives G(six V H W R))(input:derives G(source V H W R a))
 (aux:derives G(md S R0))(joint:derives G(six S H0 S R0))(size:derives G(Le(Workspace.price(Add V W))S))
 (dst:derives G(md U P))(recv:derives G(six T L U P))(rawroom:derives G(Le(bill(a 0)(a 6)(a 7))U))
 (sixroom:derives G(Le(bill(a 0)(a 6)(a 7))T)):derives G(pair T L(a 0)(a 6)(a 7)).
Proof.
 pose(B:=Add V W);pose(left:=ArithmeticAdditionCancellation.extend_right G V W);pose(right:=ArithmeticDigitBounds.extend_left G V W).
 pose(paid:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G B)size).
 pose(rs:=transitive _ _ _ _ right paid);pose(vs:=transitive _ _ _ _ left paid).
 pose(copy:=AgreementRebase.store G W R V H S R0 S H0 Code).
 pose(write:=fun xs(d:derives G(fact H(Succ V)Code xs))=>copy xs raw aux rs old joint vs d).
 pose(original:=fun opcode xs(d:derives G(fact R(Succ W)opcode xs))=>ArithmeticModelCarrier.original_fact _ _ _ _ _ _ xs rs raw aux d).
 pose(dom:=and_left _ _ _(and_right _ _ _(and_right _ _ _ input))).
 pose(cod:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ input)))).
 pose(shf:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ input))))).
 pose(two:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ input))))).
 pose(d:=and_left _ _ _ two);pose(b:=and_right _ _ _ two).
 pose(fld:=fun i xs(h:derives G(fact H(Succ V)Code xs))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i h)left).
 pose(reg:=fun i opcode xs(h:derives G(fact R(Succ W)opcode xs))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i h)right).
 assert(args:Workspace.small G(Six.slots[Succ(a 0);a 4;a 5;a 9;a 10])B).
 { apply Install.at_field;collect;first[exact(fld 0 _ dom)|exact(fld 1 _ dom)|exact(fld 1 _ cod)|exact(fld 2 _ dom)|exact(fld 2 _ cod)]. }
 pose(family:=Six.abstraction G S H0 S R0 B (Succ(a 0))(a 4)(a 5)(a 9)(a 10)joint args size(write _ dom)(write _ cod)).
 pose(v:=fun i=>nth i[a 1;a 2;a 8;a 4;a 5;a 6;a 7]Zero).
 assert(fields:Workspace.small G v B).
 { apply Install.at_field;collect;first[exact(reg 0 _ _ d)|exact(reg 1 _ _ d)|exact(reg 1 _ _ b)|exact(reg 2 _ _ d)|
   exact(reg 2 _ _ b)|exact(reg 3 _ _ d)|exact(reg 3 _ _ b)]. }
 pose(cut:=RawWrites.abstraction G S R0 B v aux fields size(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)
   ltac:(vm_compute;lia)(original _ _ shf)(original _ _ d)(original _ _ b)).
 eapply(unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aux joint (and_left _ _ _ input)
   (write _ (and_left _ _ _(and_right _ _ _ input)))family cut dst recv rawroom sixroom).
Qed.
Theorem substitute G V H W R U P T L a
 (raw:derives G(md W R))(old:derives G(six V H W R))(input:derives G(source V H W R a))
 (dst:derives G(md U P))(recv:derives G(six T L U P))(rawroom:derives G(Le(bill(a 0)(a 6)(a 7))U))
 (sixroom:derives G(Le(bill(a 0)(a 6)(a 7))T)):derives G(pair T L(a 0)(a 6)(a 7)).
Proof.
 eapply(Donor.aux G(Workspace.price(Add V W)));intros J f m P0 L0 r s;rewrite pair_ren.
 pose proof(m _ raw)as src;pose proof(m _ old)as six0;pose proof(m _ dst)as dest;pose proof(m _ recv)as six1;
 rewrite model_rename in src,dest;rewrite model_ren in six0,six1.
 pose proof(m _ input)as inp;rewrite source_ren in inp.
 pose proof(m _ rawroom)as u;pose proof(m _ sixroom)as t;cbn[rename_formula]in u,t;rewrite bill_ren in u,t.
 refine(assemble J _ _ _ _ _ _ _ _(act f a)_ P0 L0 src six0 inp r s _ dest six1 u t).
 Unshelve. unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive.
Qed.
Print Assumptions substitute.
