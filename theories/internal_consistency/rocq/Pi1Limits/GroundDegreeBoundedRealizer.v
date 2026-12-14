(** Bounded-case induction over the four constructors of the actual Good
    certificate. A finite alternative carries an equality; the last
    alternative carries the lower bound S n. All handlers end in Bottom. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRProofs.
From Pi1Limits Require Import GroundDegreeObservation.
Import ListNotations Codes.

Definition invoke t xs := spine xs (closed t).
Definition num i := closed (numeral i).
Definition obs i := closed (Kernel.observed_numeral i).
Definition obj := closed Domain.
Definition equality x y := invoke Equality [x;y].
Definition order x y := invoke Order [x;y].
Definition seen x := invoke G [x].
Definition flat xs := fold_right (fun A tail=>arrow (negate A) tail) bottom xs.
Definition small_atoms n x := map (fun i=>equality x (num i)) (indices(S n)).
Definition choices n x := small_atoms n x ++ [order (num(S n)) x].
Definition invariant n x := (* a dependent product, represented by its actual closed motive *)
 call (closed (lam Domain (InvariantAt n V0))) x.
Definition bind_choices offset xs b := fold_right (fun i rest=>
 lambda (offset+i) (negate(nth i xs bottom)) rest) b (indices(length xs)).
Definition cases n x proof k h := spine
 (map (fun i=>lambda h (nth i (choices n x) bottom) (k i (name h))) (indices(n+2))) proof.

Record object := object_at { term_of:expr; observed:expr }.
Definition numerical i := object_at (num i) (obs i).
Definition fields x := [term_of x;observed x].
Definition refl x := invoke Law_eq_refl (fields x).
Definition ord_refl x := invoke Law_order_refl (fields x).
Definition sym x y a := invoke Law_eq_sym (fields x ++ fields y ++ [a]).
Definition trans x y z a b := invoke Law_eq_trans (fields x++fields y++fields z++[a;b]).
Definition ord_trans x y z a b := invoke Law_order_trans (fields x++fields y++fields z++[a;b]).
Definition transport_order x x' y y' a b c :=
 invoke Law_order_congr (fields x++fields x'++fields y++fields y'++[a;b;c]).
Definition ground_order i j := closed (Kernel.ground_order_proof i j).
Definition unary x := object_at (invoke successor [term_of x]) (invoke g_succ_proof (fields x)).
Definition binary mul x y := object_at
 (invoke (if mul:bool then multiplication else addition) [term_of x;term_of y])
 (invoke (if mul then g_mul_proof else g_add_proof)
    [term_of x;term_of y;observed x;observed y]).
Definition congr mul x x' y y' a b :=
 invoke (if mul:bool then Law_mul_congr else Law_add_congr)
    (fields x++fields x'++fields y++fields y'++[a;b]).
Definition threshold n := numerical(S n).

(** Convert equality to a finite output or transport the numerical lower
    bound to the symbolic output. Handlers start at 32 in their telescope. *)
Definition output n x j eqj :=
 if j <=? n then call(name(32+j)) eqj else
 let t:=threshold n in let y:=numerical j in
 call(name(32+S n)) (transport_order t t y x (refl t) (sym x y eqj)
     (ground_order (S n) j)).
Definition positive n x i e :=
 if i<=?n then
 let y:=numerical i in let one:=numerical 1 in
 transport_order one one y x (refl one) (sym x y e) (ground_order 1 i)
 else ord_trans (numerical 1) (threshold n) x (ground_order 1 (S n)) e.
Definition finite_pair n mul x y i j ei ej :=
 let a:=numerical i in let b:=numerical j in let xy:=binary mul x y in
 let ab:=binary mul a b in let r:=if mul then i*j else i+j in
 output n xy r (trans xy ab (numerical r) (congr mul x a y b ei ej)
     (closed (if mul then Kernel.ground_mul_proof i j else Kernel.ground_add_proof i j))).
Definition mixed_zero n right x y h :=
 let z:=numerical 0 in let xy:=binary true x y in
 let mid:=if right:bool then binary true x z else binary true z y in
 let change:=if right then congr true x x y z (refl x) h else congr true x z y y h (refl y) in
 let cancel:=if right then invoke Law_mul_zero_right (fields x) else invoke Law_mul_zero (fields y) in
 output n xy 0 (trans xy mid z change cancel).
Definition binary_branch n mul x y i j ei ej :=
 if (i<=?n) && (j<=?n) then finite_pair n mul x y i j ei ej else
 if mul && (i=?0) then mixed_zero n false x y ei else
 if mul && (j=?0) then mixed_zero n true x y ej else
 let left_large:=negb(i<=?n) in
 let lower:=if left_large then x else y in
 let step:=if mul then
    if left_large then invoke Law_le_mul_left (fields x++fields y++[positive n y j ej])
    else invoke Law_le_mul_right (fields x++fields y++[positive n x i ei])
   else invoke (if left_large then Law_le_add_left else Law_le_add_right) (fields x++fields y) in
 call(name(32+S n))(ord_trans(threshold n)lower(binary mul x y)
   (if left_large then ei else ej) step).

Definition receive_inv n x inv z gx cx next :=
 spine [z;lambda gx (seen x)(lambda cx (flat(choices n x)) next)] inv.
Definition pack_inv n x cs := lambda 6 (closed (𝓤 8))
 (lambda 7 (arrow(seen(term_of x))(arrow(flat(choices n (term_of x)))(name 6)))
   (spine [observed x;cs] (name 7))).
Definition initial n := let z:=numerical 0 in
 pack_inv n z (bind_choices 32 (choices n (num 0)) (call(name 32)(refl z))).
Definition step n :=
 let x:=object_at(name 0)(name 2) in let y:=unary x in
 lambda 0 obj (lambda 1 (invariant n (name 0))
 (lambda 6 (closed(𝓤 8)) (lambda 7 (arrow(seen(term_of y))(arrow(flat(choices n(term_of y)))(name 6)))
 (receive_inv n (name 0)(name 1)(name 6) 2 3
   (spine [observed y;bind_choices 32 (choices n(term_of y))
    (cases n (name 0)(name 3)(fun i ei=>
      if i<=?n then output n y (S i) (invoke Law_succ_congr (fields x++fields(numerical i)++[ei]))
      else call(name(32+S n))(ord_trans(threshold n)x y ei (invoke Law_le_succ (fields x)))) 10)]
     (name 7)))))).
Definition combine n mul :=
 let x:=object_at(name 0)(name 4) in let y:=object_at(name 1)(name 8) in
 let z:=binary mul x y in
 lambda 0 obj (lambda 1 obj (lambda 2 (invariant n(name 0))(lambda 3 (invariant n(name 1))
 (lambda 6 (closed(𝓤 8)) (lambda 7 (arrow(seen(term_of z))(arrow(flat(choices n(term_of z)))(name 6)))
 (receive_inv n (name 0)(name 2)(name 6) 4 5
 (receive_inv n (name 1)(name 3)(name 6) 8 9
 (spine [observed z;bind_choices 32 (choices n(term_of z))
  (cases n (name 0)(name 5)(fun i ei=>
   cases n (name 1)(name 9)(fun j ej=>binary_branch n mul x y i j ei ej) 11) 10)] (name 7))))))))).
Definition bounded_term n :=
 let x:=object_at(name 0)(name 4) in
 let finite:=small_atoms n (name 0) in
 let inv:=spine [closed(lam Domain (InvariantAt n V0));initial n;step n;combine n false;combine n true] (name 1) in
 finish(lambda 0 obj (lambda 1 (invoke Good [name 0])
 (lambda 2 (order(name 0)(num n))
 (receive_inv n (name 0) inv (flat finite) 4 5
   (bind_choices 32 finite (cases n (name 0)(name 5)
    (fun i ei=>if i<=?n then call(name(32+i)) ei else
      call(closed(no_back n))(ord_trans (threshold n) x (numerical n) ei (name 2))) 10)))))).
