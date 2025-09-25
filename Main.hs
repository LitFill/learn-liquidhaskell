{-# OPTIONS_GHC -fplugin=LiquidHaskell #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Use camelCase" #-}

module Main where

import GHC.Types
import GHC.Arr

{-@ LIQUID "no-termination" @-}

-- average :: Foldable t => t Int -> Int
-- average xs = sum xs `div` length xs

{-@ implies :: p:Bool -> q:Bool -> {v:Bool | v <=> (p ==> q)} @-}
implies :: Bool -> Bool -> Bool
implies False False = True
implies False True  = True
implies True  True  = True
implies True  False = False

{-@ iff :: p:Bool -> q:Bool -> {v:Bool | v <=> (p <=> q)} @-}
iff :: Bool -> Bool -> Bool
iff False False = True
iff False True  = False
iff True  False = False
iff True  True  = True

{-@ type TRUE  = {v:Bool |     v} @-}
{-@ type FALSE = {v:Bool | not v} @-}

{-@ exp3 :: Bool -> Bool -> TRUE @-}
exp3 :: Bool -> Bool -> Bool
exp3 a b = a `implies` (a || b)

{-@ exDeMorgan1 :: Bool -> Bool -> TRUE @-}
exDeMorgan1 :: Bool -> Bool -> Bool
exDeMorgan1 a b = not (a || b) `iff` (not a && not b)

{-@ nn :: Int -> TRUE @-}
nn :: Int -> Bool
nn x = x < x + 1

{-@ n2 :: Int -> TRUE @-}
n2 :: Int -> Bool
n2 x = (x < 0) `implies` (0 < negate x)

{-@ n6 :: Int -> Int -> TRUE @-}
n6 :: Int -> Int -> Bool
n6 x y = (y >= 0)
    `implies` (x <= x + y)

{-@ type Zero    = {v:Int | v == 0} @-}
{-@ type NonZero = {v:Int | v /= 0} @-}

{-@ zr :: Zero @-}
zr :: Int
zr = 0

{-@ zr' :: Nat @-}
zr' :: Int
zr' = 0

{-@ one, two, three :: NonZero @-}
one, two, three :: Int
one   = 1
two   = 2
three = 3

{-@ die :: {v:String | false} -> a @-}
die :: String -> a
die = error

cannotDie :: ()
cannotDie = if 1 + 1 == (30 :: Int)
    then die "false mf"
    else ()

{-@ divide :: Int -> NonZero -> Int @-}
divide :: Int -> Int -> Int
divide _ 0 = die "divide by zero"
divide n d = n `div` d

avg2 :: Int -> Int -> Int
avg2 x y = divide (x + y) 2

{-@ avg :: {xs:[Int] | len xs > 0} -> Int @-}
avg :: [Int] -> Int
avg xs = divide total n
  where
    total = sum xs
    n     = length xs

{-@ abs' :: Int -> Nat @-}
abs' :: Int -> Int
abs' n | 0 < n = n
abs' n = negate n

calc :: IO ()
calc = do
    putStrLn "Enter numerator!"
    n <- readLn
    putStr "Enter denominator!"
    d <- readLn
    putStrLn $ result n d
    -- calc

result :: Int -> Int -> String
result n d
    | isPositive d = "Result = " ++ show (n `divide` d)
    | otherwise    = "Hmph, please enter positive denominator!"

{-@ isPositive :: x:Int -> {v:Bool | v <=> x > 0} @-}
isPositive :: Int -> Bool
isPositive x = x > 0

{-@ lAssert :: {v:Bool | v} -> a -> a @-}
lAssert :: Bool -> a -> a
lAssert True  x = x
lAssert False _ = die "yo! assertion failed buddy!"

oke :: ()
oke    = lAssert ((==) @Int 2 $ 1 + 1 ) ()

truncate' :: Int -> Int -> Int
truncate' i0 max0
    | i1 <= max1 = i0
    | otherwise  = max1 * (i0 `divide` i1)
  where
    i1   = abs' i0
    max1 = abs' max0

-- >>> flip truncate' 10 <$> [(-20), (-18)..20]
-- [-10,-10,-10,-10,-10,-10,-8,-6,-4,-2,0,2,4,6,8,10,10,10,10,10,10]

twoLangs :: [String]
twoLangs = ["Haskell", "OCaml"]

{-@ type Btwn Lo Hi = {v:Int | Lo <= v && v < Hi} @-}

{-@ data Sparse a = SP
    { spDim   :: Nat
    , spElems :: [(Btwn 0 spDim, a)] }
  @-}
data Sparse a = SP
    { spDim :: Int
    , spElems :: [(Int, a)]
    } deriving (Eq, Show)

oksparse :: Sparse String
oksparse = SP 5
    [ (0, "cat")
    , (3, "dog") ]

badsparse :: Sparse String
badsparse = SP 5
    [ (0, "cat")
    , (4, "dog") ]

{-@ type SparseN a N = {v : Sparse a | spDim v == N} @-}

{-@ dotProd :: x : [Int] -> SparseN Int (len x) -> Int @-}
dotProd :: [Int] -> Sparse Int -> Int
dotProd x (SP _ y) = go 0 y
  where
    go acc ((i, v) : y1) = go (acc + (x !! i) * v) y1
    go acc [] = acc

-- >>> dotProd [1..10] (SP 19 [(2, 12), (6, 69)])
-- 519

notnotoke :: Int
notnotoke = dotProd [1, 2] (SP 2 [(1, 1), (1, 2)])

{-@ data IncList a
        = Emp
        | (:<) { hd :: a, tl :: IncList {v : a | hd <= v}}
  @-}
data IncList a
    = Emp
    | (:<) { hd :: a, tl :: IncList a }
    deriving (Eq, Show)

infixr 9 :<

-- >>> inclist
-- (:<) {hd = 1, tl = (:<) {hd = 2, tl = (:<) {hd = 3, tl = Emp}}}

inclist :: IncList Int
inclist = 1 :< 2 :< 3 :< Emp

fromList_IncList :: (Ord a) => [a] -> IncList a
fromList_IncList = foldr ins1 Emp

ins1 :: (Ord a) => a -> IncList a -> IncList a
ins1 y Emp = y :< Emp
ins1 y (x :< xs)
    | y <= x    = y :< x :< xs
    | otherwise = x :< ins1 y xs

-- >>> fromList_IncList [2,5,6,8,7,4]
-- (:<) {hd = 2, tl = (:<) {hd = 4, tl = (:<) {hd = 5, tl = (:<) {hd = 6, tl = (:<) {hd = 7, tl = (:<) {hd = 8, tl = Emp}}}}}}

split1 :: [a] -> ([a], [a])
split1 (x : y : zs) = (x : xs, y : ys)
  where
    (xs, ys) = split1 zs
split1 xs = (xs, [])

-- >>> split1 [1..15]
-- ([1,3,5,7,9,11,13,15],[2,4,6,8,10,12,14])

merge1 :: Ord a => IncList a -> IncList a -> IncList a
merge1 xs Emp = xs
merge1 Emp ys = ys
merge1 (x :< xs) (y :< ys)
    | x <= y    = x :< merge1 xs (y :< ys)
    | otherwise = y :< merge1 (x :< xs) ys
merge1 _ _ = Emp

main :: IO ()
main = putStrLn "Hello, Haskell!" >> calc
