From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange PRAMStencil PRAMSourceTape PRAMGeneratorMachine PRAMWireControl
 PRAMScriptCost PRAMStencilScript PRAMWireGrade PRAMStencilBudget PRAMStencilRun PRAMGeneratorRates
 RAMScalarKernel RAMScalarCorrect RAMScalarAvailable RAMScalarEngine RAMStencilGrade RAMScalarFunding RAMStencilFunding RAMGeneratorBridge.
Import ListNotations.
Definition native_price x:=4*budget x.
Lemma cover w s d v:w<=s+15->d<=1+3*(1000*w^4)->v<=1+3*(1000*w^4)->2+Nat.max d v<=native_price s.
Proof. unfold native_price,budget;intros W D V;apply(Nat.pow_le_mono_l _ _ 4)in W;pose proof(Nat.pow_nonzero (s+15) 4 ltac:(lia));lia. Qed.
Local Opaque Nat.mul Nat.add Nat.pow agents RAMScalarCorrect.width budget native_price.
Lemma priced op a b:(b=0 \/In op[add;subtract;multiply])->
 @executes RAMScalarEngine.physical_machine(external op)(operand op a b)(RAMScalarCorrect.output op a b)
 (native_price(agents(operand op a b)+agents(RAMScalarCorrect.output op a b))).
Proof.
 intro Input;destruct(RAMScalarEngine.run op a b)as [d [v [Go [D V]]]];
 unfold RAMScalarCorrect.price in D,V;eapply weaken with(k:=2+Nat.max d v);[exact(operation _ _ _ _ _ Go)|].
 exact(cover (RAMScalarCorrect.width op a b) (agents(operand op a b)+agents(RAMScalarCorrect.output op a b)) d v
 (operand_size op a b Input) D V).
Qed.
Theorem available:PRAMStencilScript.available physical_machine native_price.
Proof.
 intros op x y I;destruct I as [op n Ops|op n m Ops|n].
 - destruct op;cbn [In] in Ops;try(intuition discriminate);exact(priced _ n 0 (or_introl eq_refl)).
 - destruct op;cbn [In] in Ops;try(intuition discriminate);exact(priced _ n m (or_intror Ops)).
 - exact(priced to_unary n 0 (or_introl eq_refl)).
Qed.
Local Transparent Nat.mul Nat.add Nat.pow agents native_price.
Lemma arithmetic_scale s f w:arith_cost native_price s f w<=4*arith_cost budget s f w.
Proof. induction s;cbn [arith_cost];unfold arith_one,arith_two,PRAMStencilScript.price,native_price in *;lia. Qed.
Lemma words s f k:small_word budget s f k->small_word native_price s f (4*k).
Proof. intros [N C];split;[lia|pose proof(arithmetic_scale s f []);lia]. Qed.
Lemma clocks s f k:small_clock budget s f k->small_clock native_price s f (4*k).
Proof. intros [W [P [V N]]];split;[apply words,W|];unfold PRAMStencilScript.price,native_price in *;lia. Qed.
Lemma funding_scale q:forall f k,funded budget q f k->funded native_price q f (4*k).
Proof.
 induction q;intros f k F;cbn [funded] in *.
 - exact I.
 - now apply words.
 - now apply clocks.
 - exact I.
 - destruct F;split;auto.
 - destruct F;split;auto.
 - destruct F as [C [Idx [A B]]];split;[now apply clocks|];split;[intros j J;specialize(Idx j J);unfold PRAMStencilScript.price,native_price in *;lia|].
   split;eauto.
 - destruct F as [W [A B]];split;[now apply words|split;auto].
Qed.
Theorem generated flags q:linear q=true->concrete q=true->graded flags q=true->
 exists B,polynomial B /\forall K f,length f<=length flags->RAMStencilGrade.fields flags K f->
 exists d v,@sweep physical_machine (emit q)(call(emit q)(environment f []),[])d v(finish(build q f [])) /\d<=B K /\v<=B K.
Proof.
 intros L C G;destruct(funding q flags G)as [A [PA Ready]].
 exists(fun k=>effort q (4*A k)(environment_bound(length flags)k));split.
 - apply effort_rate;[apply poly_mul;auto using poly_const|unfold environment_bound;closepolys].
 - intros K f Len Fits;pose proof(funding_scale q _ _ (Ready _ _ Len Fits))as F.
   pose proof(generator _ available q f [] _ _ L C F (Forall_nil _) (frame_bound f flags K _ Len Fits))as Run.
   destruct Run as [d [v [Go Bounds]]];exists d,v;split;[apply(follow _ _ _ _ _ Go (emitter_sealed q C)),PRAMStaticSites.site_root|exact Bounds].
Qed.
