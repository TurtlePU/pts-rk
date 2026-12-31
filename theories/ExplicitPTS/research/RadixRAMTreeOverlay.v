From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixPoolMerge.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Overlay.
Variables (Left Right Key:Set)(lc:Key->Left)(rc:Key->Right)(lp:Left->option Key)(rp:Right->option Key).
Hypotheses (lref:forall c,lp(lc c)=Some c)(rref:forall k,rp(rc k)=Some k)(rinv:forall r k,rp r=Some k->rc k=r).
Variables(ltab:Left->Left->option(graph@{Set Set Set Set} Left nat))(rtab:Right->Right->option(graph@{Set Set Set Set} Right nat))(ctab:Key->Key->option(graph@{Set Set Set Set} Key nat)).
Hypotheses(primary:forall x y h,ctab x y=Some h->ltab(lc x)(lc y)=Some(place lc h))
 (secondary:forall x y,rtab(rc x)(rc y)=option_map(place rc)(ctab x y)).
Local Abbreviation r:=(RadixPoolMerge.joinr lc rp).
Lemma secondary_hit p n g:rtab p n=Some g->RadixPoolMerge.table lc rc lp rp ltab rtab(r p)(r n)=Some(place r g).
Proof. intro Hit;unfold RadixPoolMerge.joinr at 1 2;destruct(rp p)as[a|]eqn:A;destruct(rp n)as[b|]eqn:B.
 - rewrite <-(rinv A),<-(rinv B),secondary in Hit;destruct(ctab a b)as[z|]eqn:C;try discriminate;injection Hit as <-;rewrite RadixPoolMerge.left_table,(@primary _ _ _ C);cbn[option_map];rewrite !place_twice;f_equal;apply RadixPoolMerge.place_ext;intro k;unfold RadixPoolMerge.joinr;now rewrite rref.
 - cbn[RadixPoolMerge.table];unfold RadixPoolMerge.lifted;cbn[RadixPoolMerge.view];rewrite lref,B;cbn[option_map];rewrite(rinv A),Hit;reflexivity.
 - cbn[RadixPoolMerge.table];unfold RadixPoolMerge.lifted;cbn[RadixPoolMerge.view];rewrite lref,A;cbn[option_map];rewrite(rinv B),Hit;reflexivity.
 - cbn[RadixPoolMerge.table];unfold RadixPoolMerge.lifted;cbn[RadixPoolMerge.view];now rewrite A,B,Hit. Qed.
End Overlay.
Print Assumptions secondary_hit.
