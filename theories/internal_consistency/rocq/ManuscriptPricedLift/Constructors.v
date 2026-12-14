(** Physical keys and output rows at each of the four signed instructions. *)
From ManuscriptSourceSix Require Import BinderRows.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult.
From ManuscriptPricedLift Require Import Packet.
From ManuscriptPricedLift Require Profile ApplicationRows LambdaRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation old p := (row(p 0)(p 1)).
Local Abbreviation new k p n w x y := (row(p 4)(p 5)(level k p n)w(plug k(p 7)x)(plug k(p 7)y)).
Local Abbreviation base:=AgreementApplicationResult.base.
Local Abbreviation coarse p e w:=(funded(base p)e w).
Local Abbreviation price p e w:=(Profile.cost(p 9)(p 10)e w).
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Local Ltac pack P cost :=
 let K:=fresh "rows" in pose(K:=P);exact(Packet.put _ _ _ _ _ _ _ _ _ _ _ (fst K) cost (snd K)).

Lemma refl G k p n t (M:derives G(Packet.bank p))(same:derives G(guard k p n))
 (edge:derives G(old p n(unary ERefl t)t t))(sc:derives G(fact(p 2)(p 3)Scope[n;t])):
 derives G(output k p n(unary ERefl t)t t).
Proof.
 pose(B:=l _ _ _ M);pose(A:=l _ _ _ B);pose(D:=r _ _ _ M);destruct k.
 - pack (LambdaRows.reflexive_body G p n t B same edge sc) (Profile.leaf G 1 ERefl TLam(p 9)(p 10)(p 7)t D).
 - pack (ApplicationRows.close_refl G p false n t A edge sc same) (Profile.leaf G 0 ERefl TApp(p 9)(p 10)(p 7)t D).
 - pack (ApplicationRows.close_refl G p true n t A edge sc same) (Profile.leaf G 1 ERefl TApp(p 9)(p 10)(p 7)t D).
Qed.
Lemma reduction G k p n e s t (M:derives G(Packet.bank p))(same:derives G(guard k p n))
 (edge:derives G(fact(p 1)(Succ(p 0))Context[n;e;s;t])):
 derives G(output k p n(unary EReduce e)s t).
Proof.
 pose(B:=l _ _ _ M);pose(A:=l _ _ _ B);pose(D:=r _ _ _ M);destruct k.
 - pack (LambdaRows.reduction_body G p n e s t B same edge) (Profile.leaf G 1 EReduce SLamRight(p 9)(p 10)(p 7)e D).
 - pack (ApplicationRows.close_reduce G p false n e s t A edge same) (Profile.leaf G 0 EReduce SAppLeft(p 9)(p 10)(p 7)e D).
 - pack (ApplicationRows.close_reduce G p true n e s t A edge same) (Profile.leaf G 1 EReduce SAppRight(p 9)(p 10)(p 7)e D).
Qed.
Lemma sym G k p n e s t w (M:derives G(Packet.bank p))(same:derives G(guard k p n))
 (edge:derives G(old p n e s t))(F:derives G(coarse p e w))(C:derives G(price p e w))(R:derives G(new k p n w s t)):
 derives G(output k p n(unary ESym e)t s).
Proof.
 pose(A:=l _ _ _(l _ _ _ M));pose(D:=Profile.rebuild G(p 9)(p 10)e e w w false C C);destruct k.
 - pack (LambdaRows.reverse_body G p n e s t w A same edge F R) D.
 - pack (ApplicationRows.close_sym G p false n e s t w A edge F R) D.
 - pack (ApplicationRows.close_sym G p true n e s t w A edge F R) D.
Qed.
Lemma trans G k p n e d s m t w v (M:derives G(Packet.bank p))(same:derives G(guard k p n))
 (a:derives G(old p n e s m))(b:derives G(old p n d m t))
 (F:derives G(coarse p e w))(U:derives G(coarse p d v))
 (C:derives G(price p e w))(D:derives G(price p d v))
 (L:derives G(new k p n w s m))(R:derives G(new k p n v m t)):
 derives G(output k p n(binary ETrans e d)s t).
Proof.
 pose(A:=l _ _ _(l _ _ _ M));pose(T:=Profile.rebuild G(p 9)(p 10)e d w v true C D);destruct k.
 - pack (LambdaRows.join_body G p n e d s m t w v A same a b F U L R) T.
 - pack (ApplicationRows.close_trans G p false n e d s m t w v A a b F U L R) T.
 - pack (ApplicationRows.close_trans G p true n e d s m t w v A a b F U L R) T.
Qed.
